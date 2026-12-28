"""The last proof's verifier (../last-circuit: argument.verify) as a RegScript program, and a proof as its
witness stream.

The program does what ../last-circuit/scriptgen.py's Script does, on the same proof bytes in the order it reads
them. Field arithmetic is stack code on m0; the store m1 holds every named value. The arithmetic that has no
regular shape (the public columns, the constraints, the weight's column part) is traced from the Python
verifier, as scriptgen does, and kept as codes of a few bits that a small loop interprets.
"""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "last-circuit"))
sys.setrecursionlimit(100_000)

import argument
import gl
import scriptgen as sg
import whir
from circuit import Consts, Ext, constraints, public
from gl import P, SBOXES, HALF_FULL, PARTIAL, RC_FULL, RC_PART, DIAG

import asm
from asm import Program, word, fold, canon, mulc, mac, subc, addc, split

CHUNK = 60                    # words in one absorbing hash: 480 bytes, what a register holds
LEAVES = ("word", "wit", "ent", "given")
KINDS = {"ld": 0, "tee": 1, "put": 2, "mul": 3, "add": 4, "sub": 5, "rsub": 6, "op": 7}
OPS = {"mul": 0, "add": 1, "sub": 2, "xmul": 4, "nop": 5}
PER = 32                      # units of three bits in one block of the traced arithmetic
OPC = 16                      # operands of ten bits in one piece of theirs
ESC = 4
C = "EXEC CLOBBER;"


# ------------------------------------------------------------------ the traced arithmetic as stack code
class Dag:
    """Stack code for traced values: ("ld", ref) pushes a stored value, ("tee", ref) stores the top, ("put", ref)
    stores and drops it, ("op", name) works on the top; rsub is the top less the one below. A value with several
    uses is stored at its first; a temporary's slot is free again after its last."""

    def __init__(self, leaf):
        self.leaf = leaf                      # node -> its ref
        self.where, self.left, self.fixed, self.seen = {}, {}, {}, set()
        self.free, self.temps, self.pool = [], 0, {}
        self.depth, self.deepest, self.need, self.maxk = 0, 0, {}, 0

    def count(self, v) -> None:
        if not isinstance(v, sg.Node):
            return
        self.left[v.id] = self.left.get(v.id, 0) + 1
        if v.id not in self.seen and v.op not in LEAVES:
            self.seen.add(v.id)
            for a in v.args:
                self.count(a)

    def const(self, c) -> tuple:
        c = (c % P, 0, 0) if isinstance(c, int) else tuple(c)
        if c == gl.ZERO:
            return ("zero",)
        if c[1] == c[2] == 0 and c[0] & (c[0] - 1) == 0 and c[0] < 1 << 32:      # a power of two: the program makes them
            self.maxk = max(self.maxk, c[0].bit_length() - 1)
            return ("p2", c[0].bit_length() - 1)
        return ("pool", self.pool.setdefault(c, len(self.pool)))

    def stored(self, v) -> bool:
        return not isinstance(v, sg.Node) or v.op in LEAVES + ("lift",) or v.id in self.where

    def needs(self, v) -> int:
        """The stack a value takes, were nothing shared: the deeper operand goes first."""
        if self.stored(v):
            return 1
        if v.id not in self.need:
            n = sorted(self.needs(a) for a in v.args)
            self.need[v.id] = n[0] if len(n) == 1 else max(n[1], n[0] + 1)
        return self.need[v.id]

    def push(self, out, ref) -> None:
        out.append(("ld", ref))
        self.depth += 1
        self.deepest = max(self.deepest, self.depth)

    def value(self, out: list, v) -> None:
        if not isinstance(v, sg.Node):
            return self.push(out, self.const(v))
        if v.op in LEAVES:
            return self.push(out, self.leaf(v))
        if v.op == "lift":                                   # a word is stored as an element
            assert v.args[0].op == "word"
            return self.push(out, self.leaf(v.args[0]))
        self.left[v.id] -= 1
        if v.id in self.where:
            ref = self.where[v.id]
            self.push(out, ref)
            if not self.left[v.id] and ref[0] == "tmp":
                self.free.append(ref[1])
            return
        args, op = list(v.args), {"scale": "mul", "saddc": "add"}.get(v.op, v.op)
        if v.op == "mul" and args[1] in ((0, 1, 0), (0, 0, 1)):      # times X, times X^2
            self.value(out, args[0])
            out += [("op", "xmul")] * (1 + args[1][2])
        elif op == "xmul":
            self.value(out, args[0])
            out.append(("op", "xmul"))
        else:
            a, b = args
            if op == "add" and not isinstance(b, sg.Node) and b[1] == b[2] == 0 and P - b[0] < 1 << 32:
                op, b = "sub", (P - b[0], 0, 0)                 # less a small number
            if op != "sub" and (self.stored(a) and not self.stored(b)
                                or not self.stored(a) and not self.stored(b) and self.needs(b) > self.needs(a)):
                a, b = b, a
            elif op == "sub" and self.stored(a) and not self.stored(b):
                a, b, op = b, a, "rsub"
            self.value(out, a)
            self.value(out, b)
            out.append(("op", op))
            self.depth -= 1
        if v.id in self.fixed:
            self.where[v.id] = self.fixed[v.id]
            out += [("put", self.where[v.id]), ("ld", self.where[v.id])]
        elif self.left[v.id]:
            self.where[v.id] = ("tmp", self.temps)
            self.temps += 1
            out.append(("tee", self.where[v.id]))

    def program(self, outputs: list) -> list:
        """outputs: (value, the ref that is to hold it)."""
        out = []
        for v, ref in outputs:
            assert not (isinstance(v, sg.Node) and self.where.get(v.id) == ref)
            self.value(out, v)
            if out[-2:] == [("put", ref), ("ld", ref)]:
                out.pop()
            else:
                out.append(("put", ref))
            self.depth -= 1
        merged = []                                            # a stored operand and its operation as one code
        for kind, x in out:
            if kind == "op" and x in ("mul", "add", "sub", "rsub") and merged[-1][0] == "ld":
                merged[-1] = (x, merged[-1][1])
            else:
                merged.append((kind, x))
        assert ("op", "rsub") not in merged
        return merged


def trace(lay, wp) -> dict:
    """The verifier's irregular arithmetic on symbolic values: what it reads and what comes of it."""
    n = lay.n
    cur, nxt = argument.slots(lay)
    tracer, got, PCON = sg.Tracer(), {}, object()
    def no_perm(F, I, sb): return [PCON] * SBOXES, pout
    def no_rows(rho, x, same, nx): got.update(same=same, nx=nx)
    bind = sg.E(tracer.node("given", "bind", 0))
    def stored(v):
        nd = getattr(v, "node", None)
        if nd is not None and nd.op == "lift":
            nd = nd.args[0]
        return nd is not None and nd.op in ("word", "wit") and nd.args[0] == "consts"
    def tie(lay, cs):
        vals = list(reversed(cs.exported(lay)))
        while vals and vals[0] == gl.ZERO:
            vals.pop(0)
        k = 0
        while k < len(vals) and stored(vals[k]):
            k += 1
        got.update(tie=vals[:k], kappa=cs.kappa)
        acc = sg.E(tracer.node("given", "tie", 0))
        for v in vals[k:]:
            acc = sg.t_add(sg.t_mul(acc, cs.kappa), v)
        return acc
    with sg.tracing(tracer, c_perm_air=no_perm, a_rows_weight=no_rows, c_elem=sg.elem, c_bind_value=lambda lay, cs: bind,
                    c_tie_value=tie):
        T = sg.T
        cs = sg.symbolic_consts(lay)
        rho = [sg.E(T.node("ent", "rho", i)) for i in range(n)]
        pub, _ = public(lay, cs).at(rho)
        cells = [sg.E(T.node("wit", "val", k)) for k in range(len(cur))]
        nexts = [sg.E(T.node("wit", "val", len(cur) + k)) for k in range(len(nxt))]
        rows = [argument.expand(g, v, lay.ncols) for g, v in ((cur, cells), (nxt, nexts))]
        pout = [sg.E(T.node("given", "pout", i)) for i in range(8)]
        scalar, wide = constraints(lay, Ext, rows[0], rows[1], pub)
        assert all(v is PCON for _, v in scalar[:SBOXES]) and not any(v is PCON for _, v in scalar[SBOXES:])
        theta = sg.E(T.node("given", "theta", 0))
        pw, shift = argument.powers(lay, theta)
        sn = sg.t_mul(shift, argument.batch(pw, nxt, nexts))
        point = [sg.E(T.node("ent", "pt", i)) for i in range(wp.m)]
        argument.weight_at(lay, pw, shift, rho, point)
    return dict(scalar=[v for _, v in scalar[SBOXES:]], wide=[v for _, v in wide], pw=pw, sn=sn, nodes=len(tracer.memo), **got)


# ------------------------------------------------------------------ the program
def zeros(nbytes: int) -> str:
    out = []
    for z in (256, 128, 64, 48, 32, 24, 16, 8):
        while nbytes >= z:
            out.append(f"z{z}")
            nbytes -= z
    assert not nbytes
    return " ".join(out)


def tree(pg, D: int, Qmax: int, join: str = "") -> None:
    """The multiproof's routines. M holds a level's nodes, index then digest, the lowest index oldest: mins puts
    the node in r0 in its place, mlv takes the nodes a level up with the digests it reads, mroot compares what is
    left with r7. Equal indices stay apart, as in whir.multi_levels."""
    pg.routine("mins", join + f"SLICE bytes r6 r0 0 8; COUNT r5 @M; MOVE r4 z8; REPEAT(0..={Qmax - 2}) {{ LT r3 i r5; IF r3 {{ "
               "POPFRONT r1 @M; SLICE bytes r2 r1 0 8; LT r3 r6 r2; LT r3 r4 r3; IF r3 { PUSH @M r0; ADD r4 b1 b0; } "
               "PUSH @M r1; } } IF r4 { } ELSE { PUSH @M r0; }")
    pg.routine("mlv", f"COUNT r5 @M; MOVE r4 z8; REPEAT(0..={Qmax - 1}) {{ LT r3 r4 r5; IF r3 {{ POPFRONT r0 @M; ADD r4 r4 b1; "
               f"SLICE bytes r6 r0 0 8; SLICE bytes r0 r0 8 {D}; SLICE bits r2 r6 63 1 PAD 8; "
               f"IF r2 {{ READ r1 {D}; HASH r0 {D} r1 r0; }} ELSE {{ LT r3 r4 r5; IF r3 {{ COUNT r7 @M; SUB r7 r7 b1; "
               "BREAD r1 @M r7; SLICE bytes r7 r1 0 8; ADD r8 r6 b1; NUMEQUAL r3 r7 r8; } "
               f"IF r3 {{ POPFRONT r1 @M; ADD r4 r4 b1; SLICE bytes r1 r1 8 {D}; }} ELSE {{ READ r1 {D}; }} "
               f"HASH r0 {D} r0 r1; }} SLICE bits r6 r6 0 63 PAD 8; JOIN r0 r6 r0; PUSH @M r0; }} }}")
    pg.routine("mroot", f"REPEAT(0..={Qmax - 1}) {{ COUNT r5 @M; IF r5 {{ POP r0 @M; SLICE bytes r0 r0 8 {D}; VERIFY_EQUAL r0 r7; }} }}")


def build(lay, wp, H, expect: dict = None, upto: int = 99, budget: int = None) -> tuple:
    """(the program's text, what it holds). expect: values by checkpoint, compared when the program reaches it;
    upto: stop after that stage; both for the tests."""
    expect = expect or {}
    n, m, R, ks, Qs, D, mf = lay.n, wp.m, wp.rounds, wp.ks, wp.queries, H.digest_bytes, wp.m_final
    cur, nxt = argument.slots(lay)
    NC, NN, NV = len(cur), len(nxt), len(cur) + len(nxt)
    _, NW = sg.offsets(lay)
    at = lay.at
    sb0 = at["zsq"] + (at["sb"] - at["zsq"]) // 4              # the first S-box cell among the opened values
    assert at["sb"] == cur[sb0][0] and [e for e, _ in cur[:8]] == list(range(8))
    assert wp.multi and wp.ood == 1 and wp.m_final <= 6 and max(Qs) >= 2 and whir.CHUNK == CHUNK and argument.D == 7
    kmax, Qmax, Dmax = max(ks), max(Qs), wp.depth(0)
    assert all(wp.depth(i) <= Dmax for i in range(R)), "zpow reads the first round's bits of an index"
    DV = argument.D

    # ---- the traced arithmetic, and the store's slots
    tr = trace(lay, wp)
    ns, nw_ = len(tr["scalar"]) + SBOXES, len(tr["wide"])
    ntri = -(-ns // 3)
    runs, last = [], None                                      # the opened cells by powers of theta, from the last
    for e, _ in reversed(cur):
        gap = 1 if last is None else last - e
        if runs and runs[-1][0] == gap:
            runs[-1][1] += 1
        else:
            runs.append([gap, 1])
        last = e
    gaps = sorted({g for g, _ in runs} - {1})

    def leaf(nd):
        kind, k = nd.args
        if nd.op in ("word", "wit") and kind == "consts":
            (used_ext if nd.op == "wit" else used_word).add(k // 8)
            return ("cw", k // 8)
        return {"val": ("val", k), "rho": ("rho", k), "pt": ("pt", k), "pout": ("pout", k)}.get(kind, ("name", kind))
    used_ext, used_word = set(), set()
    dag = Dag(leaf)
    outs1 = [(tr["pw"][g], ("name", f"pw{g}")) for g in gaps] + [(tr["sn"], ("name", "sn"))]
    outs2 = ([(v, ("sc", SBOXES + k)) for k, v in enumerate(tr["scalar"])] + [(v, ("wide", k)) for k, v in enumerate(tr["wide"])]
             + [(tr["same"], ("name", "same")), (tr["nx"], ("name", "nx"))])
    outs1, outs2 = ([(v.node if isinstance(v, sg.E) else v, ref) for v, ref in o] for o in (outs1, outs2))
    for v, ref in outs1 + outs2:
        dag.count(v)
        if isinstance(v, sg.Node):
            dag.fixed.setdefault(v.id, ref)
    code1, code2 = dag.program(outs1), dag.program(outs2)
    assert not used_ext & used_word, "a constant is read both as a word and as the start of an element"

    slot, top = {}, [1]                                        # slot 0 stays zero
    def take(name, count=1):
        slot[name], top[0] = top[0], top[0] + count
    def cref(v):
        nd = v.node.args[0] if v.node.op == "lift" else v.node
        return leaf(nd)
    tie_ref, kap_ref = [cref(v) for v in tr["tie"]], cref(tr["kappa"])
    # the constants from the first that is read as an element: an element or a word a slot, in their order
    items, w = [], min(used_ext, default=NW)
    cmap = {k: k for k in range(w)}
    while w < NW:
        cmap[w] = min(used_ext, default=NW) + len(items)
        items.append("E" if w in used_ext else "W")
        w += 3 if w in used_ext else 1
    while items and items[-1] == "W":
        items.pop()
    for name in ["same", "nx", "sn", "tie"] + [f"pw{g}" for g in gaps] + ["lam", "theta", "bind", "claimz"]:
        take(name)
    take("one", dag.maxk + 1)                                  # the powers of two, from 1
    take("pout", 8)
    take("rho", n + 1)
    take("pt", m + kmax + 1)
    pool = sorted(dag.pool, key=dag.pool.get)
    assert all(len(c) == 3 for c in pool), [c for c in pool if len(c) != 3]
    pool_w = [c for c in pool if c[1] == c[2] == 0]
    pool_e = [c for c in pool if c not in pool_w]
    order = {c: k for k, c in enumerate(pool_w + pool_e)}
    take("pool", len(pool) + 1)
    take("wide", nw_)
    take("sc", 3 * ntri + 1)
    take("tmp", dag.temps + 1)
    take("cw", min(used_ext, default=NW) + len(items) + 1)     # the words are first written past it, sixty at a time
    take("val", NV)                                            # and the opened values twenty at a time
    take("fin", 20 * -(-(1 << mf) // 20) + 1)
    NS = max(top[0], slot["cw"] + CHUNK * -(-NW // CHUNK) + 1, slot["val"] + 20 * -(-NV // 20) + 1)

    def at_(ref) -> int:
        kind = ref[0]
        if kind == "zero":
            return 0
        if kind == "pool":
            return slot["pool"] + order[pool[ref[1]]]
        if kind == "p2":
            return slot["one"] + ref[1]
        if kind == "cw":
            return slot["cw"] + cmap[ref[1]]
        return slot[ref[1]] if kind == "name" else slot[kind] + ref[1]

    operands = []
    def encode(code: list) -> bytes:
        """PER units of three bits a block. 0 to 3: a stored value, alone or multiplied, added or subtracted;
        5, 6: the product and the sum of the top two; 7: the top into the next temporary; 4 and then 0: the top
        into a slot, 1: times X, 2: the difference, 3: a stored value less the top. The slots, ten bits each, are
        apart, in the order they are used."""
        units = []
        for kind, x in code:
            if kind == "op":
                units += {"mul": [5], "add": [6], "sub": [ESC, 2], "xmul": [ESC, 1]}[x]
            elif kind == "tee":
                units.append(7)
            else:
                units += {"ld": [0], "mul": [1], "add": [2], "sub": [3], "put": [ESC, 0], "rsub": [ESC, 3]}[kind]
                assert at_(x) < 1024
                operands.append(at_(x))
        pad = -len(units) % PER
        units += [ESC, 5] * (pad // 2) + [ESC] * (pad % 2)
        bits = "".join(f"{u:03b}" for u in units)
        return int(bits, 2).to_bytes(len(bits) // 8, "big")

    # ---- regions, cursors, routines
    pg = Program()
    pg.region("V", "EMPTY bytes24*", dag.deepest + 16)
    pg.region("S", "FILL(0) u192", NS, ("cl", "cs", "cw", "cv", "cr", "cp", "ca", "csb", "ccons", "cq", "cf", "cc", "cx", "ct"))
    pg.region("A", "FILL(0) u192", 64, ("cm",))
    pg.region("B", "FILL(0) u192", 8)
    pg.region("Stw", "EMPTY u64", 32)
    pg.region("K", "EMPTY bytes480*", 6)
    pg.region("Rt", "EMPTY bytes32*", 3)
    pg.region("M", f"EMPTY u{8 * (8 + D)}", Qmax + 1)
    pg.region("Tm", "EMPTY u192", 2 * sum(q + 1 for q in Qs[:-1]) + 2)
    pg.region("RC", "EMPTY u64", SBOXES + 1, ("crc",))
    pg.region("Q", "EMPTY u64", OPC * -(-(sum(k not in ("op", "tee") for k, _ in code1 + code2)) // OPC))
    asm.field(pg)
    pg.routine("ld", "PUSH m0 r0;", 1)
    pg.routine("st", "POP r0 m0; BWRITE @S $cs r0;", 1)
    pg.routine("dup", "MOVE push(m0) m0[0];")
    pg.routine("swap", "POP r0 m0; POP r1 m0; PUSH m0 r0; PUSH m0 r1;")
    pg.routine("sq", f"HASH r11 32 r11; MOVE r0 r11; CALL &chal {C}")
    made = set()

    def F(text: str) -> str:
        """Stack code: a routine's name; @name pushes a slot and !name pops into one; cur+=1 and the like push
        the slot a cursor then names; b3 and b3! push and pop the fourth cell of B."""
        calls = []
        for tok in text.split():
            if tok[0] in "@!":
                ref = tok[1:].split(".")
                k = slot[ref[0]] + (int(ref[1]) if len(ref) > 1 else 0)
                calls.append(f"CALL &{'ld' if tok[0] == '@' else 'st'} ARGS ${'cl' if tok[0] == '@' else 'cs'}={k} CLOBBER;")
            elif tok[0] == "c" and (tok[-1].isdigit() or tok in pg.cursors):
                calls.append(f"CALL &ld ARGS ${tok} CLOBBER;")
            else:
                name = tok.replace("!", "w")
                if tok[0] == "b" and tok[1].isdigit() and name not in made:
                    made.add(name)
                    pg.routine(name, f"POP r0 m0; BWRITE @B {tok[1]} r0;" if tok[-1] == "!" else f"MOVE push(m0) @B[{tok[1]}];")
                calls.append(f"CALL &{name} {C}")
        return calls[0] if len(calls) == 1 else "BATCH { " + " ".join(calls) + " }"

    def seek(cursor: str, k: int) -> str: return f"BREAD r0 @S ${cursor}={k};"
    def check(name: str) -> list:
        return [f"MOVE r0 m0[0]; VERIFY_EQUAL r0 {asm.ext(expect[name])};"] if name in expect else []
    def work(bits: int) -> str:
        return f"CALL &nonce {C} SLICE bits r1 r1 0 {bits} PAD 8; VERIFY_EQUAL r1 z8;" if bits else ""

    # the constants' words, sixty from r0 into the store; the opened values, twenty from r9
    pg.routine("rd", "READ r9 240; READ r1 240; JOIN r9 r9 r1; HASH r11 32 r11 r9;")
    pg.routine("words", "REPEAT(0..=59) { SLICE bytes[i] r1 r9 0 8; BYTEREV r1 r1; LT r2 r13 r1; VERIFY_EQUAL r2 z8; "
                        "JOIN r1 z16 r1; BWRITE @S $cw+=1 r1; }")
    pg.routine("ext3", "BREAD r2 @S $cw+=1; BREAD r1 @S $cw+=1; BREAD r0 @S $cw+=1; SLICE bytes r2 r2 16 8; "
                       "SLICE bytes r1 r1 16 8; SLICE bytes r0 r0 16 8; JOIN r0 r0 r1 r2; BWRITE @S $cx+=1 r0;")
    pg.routine("exts", f"REPEAT(0..=19) {{ SLICE bytes[i] r0 r9 0 24; BYTEREV r0 r0; CALL &rcheck {C} BWRITE @S $cv+=1 r0; }}")

    # Poseidon2's layers on the 24 words of the state, a coordinate at a time: the eight oldest words in, eight
    # new ones out behind them
    cols = [gl.external(gl.Base, [int(j == c) for j in range(8)]) for c in range(8)]
    ext_m = bytes(cols[c][r] for r in range(8) for c in range(8))
    drop8 = "REPEAT(0..=7) { POPFRONT r0 @Stw; }"
    pg.routine("lin3", f"CONST r5 0x{ext_m.hex()}; REPEAT(0..=2) {{ REPEAT(0..=7) {{ SLICE bytes[i] r6 r5 0 8; MOVE r1 z8; "
                       "MOVE r8 z8; REPEAT(0..=7) { SLICE bytes[i] r3 r6 0 1 PAD 8; MULADD r1 r2 r3 @Stw[oldest+i] r1 b0; "
                       "ADD r8 r8 r2; } " + f"CALL &red {C} PUSH @Stw r1; }} {drop8} }}")
    diag = b"".join(d.to_bytes(8, "big") for d in DIAG)
    pg.routine("intl3", f"CONST r7 0x{diag.hex()}; REPEAT(0..=2) {{ MOVE r3 z8; MOVE r4 z8; "
                        "REPEAT(0..=7) { MULADD r3 r2 b1 @Stw[oldest+i] r3 b0; ADD r4 r4 r2; } "
                        "REPEAT(0..=7) { SLICE bytes[i] r5 r7 0 8; MULADD r1 r8 r5 @Stw[oldest+i] r3 b0; ADD r8 r8 r4; "
                        + f"CALL &red {C} PUSH @Stw r1; }} {drop8} }}")
    get3 = "BREAD r0 @Stw 23-i; BREAD r1 @Stw 15-i; BREAD r2 @Stw 7-i; "
    # one S-box: the cell's constraint into the store, the cell into the state
    pg.routine("sb1", "BREAD r0 @S $csb+=1; PUSH m0 r0; " + get3 + "BREAD r3 @RC $crc+=1; " + addc("r2", "r4", "r3", "r2", "r3")
               + "JOIN push(m0) r0 r1 r2; " + F("dup dup mul dup dup mul mul mul sub") + " POP r0 m0; BWRITE @S $ccons+=1 r0; "
               "BREAD r0 @S $csb; SLICE bytes r1 r0 0 8; BWRITE @Stw 23-i r1; SLICE bytes r1 r0 8 8; BWRITE @Stw 15-i r1; "
               "SLICE bytes r1 r0 16 8; BWRITE @Stw 7-i r1;")

    # the traced arithmetic's interpreter: r11 holds a block of codes
    load = "POPFRONT r0 @Q; BREAD r0 @S r0; PUSH m0 r0; "
    pg.routine("run", f"REPEAT(0..={PER - 1}) {{ SLICE bits[i] r2 r11 5 3 PAD 8; SLICE bits[i] r1 r11 8 3 PAD 8; "
               f"NUMEQUAL r2 r2 b{ESC}; IF r2 {{ LT r2 r1 b2; "
               f"IF r2 {{ IF r1 {{ CALL &xmul {C} }} ELSE {{ POPFRONT r0 @Q; POP r2 m0; BWRITE @S r0 r2; }} }} "
               f"ELSE {{ LT r2 r1 b4; IF r2 {{ NUMEQUAL r2 r1 b3; IF r2 {{ {load}CALL &swap {C} }} CALL &sub {C} }} }} }} "
               f"ELSE {{ LT r2 r1 b4; IF r2 {{ {load}}} ELSE {{ SUB r1 r1 b4; }} "
               f"IF r1 {{ LT r3 r1 b2; IF r3 {{ CALL &mul {C} }} ELSE {{ LT r3 r1 b3; IF r3 {{ CALL &add {C} }} "
               f"ELSE {{ IF r2 {{ CALL &sub {C} }} ELSE {{ MOVE r2 m0[0]; BWRITE @S $ct+=1 r2; }} }} }} }} }} }}")

    # the opening's pieces
    pg.routine("nonce", f"READ r1 {whir.NONCE}; HASH r11 32 r11 r1; SLICE bytes r1 r11 0 8; BYTEREV r1 r1;")
    # a sumcheck message in r9: the challenge into the point, the claim on the stack on
    pg.routine("ssb", f"BYTEREV r9 r9; REPEAT(0..=1) {{ SLICE bytes[i] r0 r9 0 24; CALL &rcheck {C} BWRITE @B 1-i r0; }} "
               f"CALL &sq {C} POP r0 m0; BWRITE @B 2 r0; BWRITE @S $cp+=1 r0; "
               + F("b0 sub b0 sub b1 sub b2 b1 mul add b2 mul b0 add"))
    # the monomials of the round's challenges, A[1 + e] for e's bits; more levels than the round has do no harm
    pg.routine("mst", f"BREAD r0 @A i+1; PUSH m0 r0; MOVE push(m0) @B[3]; CALL &mul {C} POP r0 m0;")
    pg.routine("mono", "JOIN r0 z16 z7 b1; BWRITE @A 1 r0; " + " ".join(
        f"BREAD r0 @S $ca+=1; BWRITE @B 3 r0; REPEAT(0..={(1 << l) - 1}) {{ CALL &mst {C} BWRITE @A i+{1 + (1 << l)} r0; }}"
        for l in range(kmax)))
    # a leaf's words against the monomials: r5, r6, r7 collect the sum's three coordinates, below 2^64
    pg.routine("lbeg", "MOVE r1 z8; PUSH @Stw r1; PUSH @Stw r1; PUSH @Stw r1; BREAD r0 @A $cm=0;")
    pg.routine("lp", "SLICE bytes[i] r3 r9 0 8; BYTEREV r3 r3; LT r2 r13 r3; VERIFY_EQUAL r2 z8; BREAD r0 @A $cm+=1; "
               f"REPEAT(0..=2) {{ SLICE bytes[i] r2 r0 0 8; MULADD r1 r8 r3 r2 @Stw[i] b0; CALL &red3 {C} BWRITE @Stw i r1; }}")
    pg.routine("lend", "REPEAT(0..=2) { POP r1 @Stw; " + canon("r1", "r8") + "PUSH m0 r1; } JOIN push(m0) pop(m0):3;")
    # w^j for the index j in r10 and the round's root of unity w in r5, into r9
    pg.routine("zpow", f"ADD r1 b1 b0; REPEAT(0..={Dmax - 1}) {{ MUL r1 r8 r1 r1; CALL &red {C} "
               f"SLICE bits[i] r2 r10 {64 - Dmax} 1 PAD 8; IF r2 {{ MUL r1 r8 r1 r5; CALL &red {C} }} }} MOVE r9 r1;")
    # the final polynomial at the word r9, by Horner's rule on r5, r6, r7
    pg.routine("hst", f"BREAD r0 @S $cf-=1; REPEAT(0..=2) {{ SLICE bytes[i] r2 r0 0 8; MULADD r1 r8 @Stw[i] r9 r2 b0; "
               f"CALL &red3 {C} BWRITE @Stw i r1; }}")
    tree(pg, D, Qmax, "JOIN r0 r10 r0; ")
    # a term of the weight: its coefficient onto the stack, its point into B[0]; then a factor a variable, for a
    # point that is a word and for one that is an element
    pg.routine("tget", "POP r0 @Tm; PUSH m0 r0; POP r0 @Tm; BWRITE @B 0 r0;")
    pg.routine("tsq", f"BREAD r0 @B 0; SLICE bytes r5 r0 16 8; MUL r1 r8 r5 r5; CALL &red {C} JOIN r0 z16 r1; BWRITE @B 0 r0; "
               + subc("r6", "r3", "b1", "r5") + subc("r5", "r3", "r5", "r6") + "BREAD r0 @S $cp+=1; "
               f"REPEAT(0..=2) {{ SLICE bytes[i] r2 r0 0 8; MUL r1 r8 r2 r5; CALL &redp {C} }} POP r2 m0; "
               + addc("r2", "r3", "r6", "r2", "r6") + f"PUSH m0 r2; JOIN push(m0) pop(m0):3; CALL &mul {C}")
    pg.routine("tso", F("b0 cp+=1 mul dup add @one b0 sub cp sub add mul b0 dup mul b0!"))
    pg.routine("fst", f"BREAD r0 @A 2i+1; PUSH m0 r0; MOVE push(m0) @B[3]; CALL &mul {C} BREAD r0 @A 2i; PUSH m0 r0; "
               f"CALL &add {C} POP r0 m0; BWRITE @A i r0;")

    assert wp.fold_pow and wp.query_pow and all(wp.qpow(i) for i in range(R))
    pg.routine("sfold", f"READ r9 48; HASH r11 32 r11 r9; {work(wp.fold_pow)} CALL &ssb {C}")
    # a round but the last, after its sumcheck: the next root, the point outside the domain and the value there, the
    # queries' nonce (its hash below the word in r0) and seed, the challenge that batches them
    pg.routine("rnd", f"UNPACK r10 r0 ube; READ r0 {D}; HASH r11 32 r11 r0; PUSH @Rt r0; CALL &sq {C} POP r0 m0; PUSH @Tm r0; "
               f"READ r9 24; HASH r11 32 r11 r9; BYTEREV r0 r9; CALL &rcheck {C} PUSH m0 r0; CALL &nonce {C} LT r1 r1 r10; "
               f"VERIFY r1; PUSH @K r11; CALL &sq {C} POP r0 m0; BWRITE @B 5 r0; BWRITE @B 4 r0; PUSH @Tm r0; " + F("b4 mul add"), 1)
    pg.routine("qh", "BREAD r0 @K 0; HASH r0 8 r0 i z3; BYTEREV r0 r0;")
    pg.routine("pst", f"READ r1 {D}; SLICE bits r2 r10 63 1 PAD 8; IF r2 {{ HASH r0 {D} r1 r0; }} ELSE {{ HASH r0 {D} r0 r1; }} "
                      "SLICE bits r10 r10 0 63 PAD 8;")
    pg.routine("qt", f"CALL &mins {C} JOIN r0 z16 r9; PUSH @Tm r0; " + F("b4 b5 mul b4! b4 mul add") + " MOVE r0 @B[4]; PUSH @Tm r0;")
    pg.routine("mrt", f"POP r0 @K; POPFRONT r7 @Rt; CALL &mroot {C}")

    # ---- the main program
    M = pg.main
    def blocks(label: str, data: bytes) -> str:
        nb = PER * 3 // 8
        return (f"PUSH @K r11; MOVE r11 z16; REPEAT(0..={len(data) // nb - 1}) {{ SLICE bytes r0 r11 {nb} 1; "
                f"SLICE bytes[i] r1 PROGRAM @d[{spans[label]}..{spans[label] + nb}]; JOIN r11 r0 r1; CALL &run {C} }} POP r11 @K;")

    def absorb_exts(count: int, where: int) -> list:
        """count elements from the stream into the transcript, sixty words at a time, and into the store."""
        full, rest = divmod(count, 20)
        tail = f"HASH r11 32 r11 r9; {{}}CALL &exts {C}"
        out = [seek("cv", where - 1)]
        if full:
            out.append(f"REPEAT(0..={full - 1}) {{ CALL &rd {C} CALL &exts {C} }}")
        if rest:
            nb = 24 * rest
            out.append((f"READ r9 {nb}; " if nb <= 255 else f"READ r9 240; READ r1 {nb - 240}; JOIN r9 r9 r1; ")
                       + tail.format(f"JOIN r9 r9 {zeros(480 - nb)}; "))
        return out

    # 1: the constants, into the transcript sixty words at a time and into the store; the big step's bind value
    M.append("# constants")
    rcs = [c for r in RC_FULL[:HALF_FULL] for c in r] + RC_PART + [c for r in RC_FULL[HALF_FULL:] for c in r]
    rcb = b"".join(c.to_bytes(8, "big") for c in rcs)
    data1, data2 = encode(code1), encode(code2)
    operands += [0] * (-len(operands) % OPC)
    bits = "".join(f"{u:010b}" for u in operands)
    dataq = int(bits, 2).to_bytes(len(bits) // 8, "big")
    TAG = b"last-circuit/v0"
    assert hashlib.sha256(TAG).digest() == sg.INIT
    spans, blob = {}, b""
    for name, part in (("rc", rcb), ("d1", data1), ("d2", data2), ("q", dataq)):
        spans[name], blob = len(blob), blob + part
    M += [asm.START, f"CONST r11 0x{TAG.hex()}; HASH r11 32 r11;", f"DATA! @d 0x{blob.hex()};",
          seek("cw", slot["one"] - 1) + f" ADD r1 b1 b0; REPEAT(0..={dag.maxk}) {{ JOIN r0 z16 r1; BWRITE @S $cw+=1 r0; ADD r1 r1 r1; }}",
          seek("cw", slot["pool"] - 1)]
    for group, size in ((pool_w, 8), (pool_e, 24)):
        for a in range(0, len(group), 480 // size):
            part = group[a:a + 480 // size]
            blob = b"".join(c[0].to_bytes(8, "big") if size == 8 else bytes.fromhex(asm.ext(c)[2:]) for c in part)
            M.append(f"CONST r9 0x{blob.hex()}; REPEAT(0..={len(part) - 1}) {{ SLICE bytes[i] r1 r9 0 {size}; "
                     + ("JOIN r1 z16 r1; " if size == 8 else "") + "BWRITE @S $cw+=1 r1; }")
    bw = [8] * sg.KEY + [4] * sg.OUT + [8] * (NW - sg.KEY - sg.OUT) if sg.packs(lay) else [8] * NW
    NB = NW - 9

    def read(lo: int, hi: int, first: bool) -> list:
        """The words lo .. hi - 1 from the stream onto r0, eight bytes each."""
        out, w = [], lo
        while w < hi:
            e = w
            while e < hi and bw[e] == bw[w]:
                e += 1
            if bw[w] == 8:
                for a in range(w, e, 30):
                    nb = 8 * (min(a + 30, e) - a)
                    out.append(f"READ r9 {nb};" if first else f"READ r1 {nb}; JOIN r9 r9 r1;")
                    first = False
            else:
                out += ['MOVE r9 z"";'] * first + [f"REPEAT(0..={e - w - 1}) {{ READ r1 4; JOIN r9 r9 r1 z4; }}"]
                first = False
            w = e
        return out
    M.append(seek("cw", slot["cw"] - 1))
    for c in range(0, NW, CHUNK):
        hi = min(c + CHUNK, NW)
        if c == NB:
            M.append("PUSH @K r11;")
        if c < NB < hi:
            part = read(c, NB, True) + ["HASH r1 32 r11 r9; PUSH @K r1;"] + read(NB, hi, False)
        else:
            part = read(c, hi, True)
        part.append("HASH r11 32 r11 r9;" + (f" JOIN r9 r9 {zeros(8 * (c + CHUNK - hi))};" if hi < c + CHUNK else "")
                    + f" CALL &words {C}")
        M.append(" ".join(part).replace("READ r9 240; READ r1 240; JOIN r9 r9 r1; HASH r11 32 r11 r9;", f"CALL &rd {C}"))
    if NB == CHUNK * -(-NW // CHUNK):
        M.append("PUSH @K r11;")
    M += [f"POP r0 @K; HASH r0 32 r0; CALL &chal {C} " + F("!bind")]
    if items:                                                  # the constants that are read as elements, moved up
        M.append(seek("cw", slot["cw"] + min(used_ext) - 1) + " " + seek("cx", slot["cw"] + min(used_ext) - 1))
    one_ = {"E": f"CALL &ext3 {C}", "W": "BREAD r0 @S $cw+=1; BWRITE @S $cx+=1 r0;"}
    k = 0
    while k < len(items):
        best = (1, 1)
        for per in (1, 2):
            cnt = 1
            while items[k + per * cnt:k + per * (cnt + 1)] == items[k:k + per]:
                cnt += 1
            if per * cnt > best[0] * best[1] and len(items[k:k + per]) == per:
                best = (per, cnt)
        per, cnt = best
        M.append(f"REPEAT(0..={cnt - 1}) {{ " + " ".join(one_[t] for t in items[k:k + per]) + " }")
        k += per * cnt
    # the tie value: the stored constants by powers of kappa
    tie_at = [at_(r) for r in tie_ref]
    steps = [a - b for a, b in zip(tie_at, tie_at[1:])]
    M.append(seek("cw", tie_at[0]) + " PUSH m0 r0;")
    k = 0
    while k < len(steps):
        best = (1, 1)
        for per in (1, 2):
            cnt = 1
            while steps[k + per * cnt:k + per * (cnt + 1)] == steps[k:k + per]:
                cnt += 1
            if per * cnt > best[0] * best[1] and len(steps[k:k + per]) == per:
                best = (per, cnt)
        per, cnt = best
        M.append(f"REPEAT(0..={cnt - 1}) {{ BATCH {{ " + " ".join(
            f"CALL &ld ARGS $cl={at_(kap_ref)} CLOBBER; CALL &mul {C} CALL &ld ARGS $cw-={d} CLOBBER; CALL &add {C}"
            for d in steps[k:k + per]) + " } }")
        k += per * cnt
    M.append(F("!tie"))
    stage = [1]
    def done() -> bool:
        stage[0] += 1
        return stage[0] > upto
    if done():
        return pg.source(), {}

    # 2: the commitment, the zerocheck's challenges (tau in A) and its rounds; the claim stays on the stack
    M.append("# zerocheck")
    M += [f"READ r0 {D}; HASH r11 32 r11 r0; PUSH @Rt r0;",
          f"REPEAT(0..={n - 1}) {{ CALL &sq {C} POP r0 m0; BWRITE @A i r0; }}",
          f"CALL &sq {C} " + F("!lam"),
          "MOVE push(m0) z24; " + seek("cr", slot["rho"] - 1),
          f"REPEAT(0..={n - 1}) {{ READ r9 {24 * DV}; HASH r11 32 r11 r9; "
          f"REPEAT(0..={DV - 1}) {{ SLICE bytes[i] r0 r9 0 24; BYTEREV r0 r0; CALL &rcheck {C} BWRITE @B i+1 r0; }} "
          f"MOVE push(m0) @B[1]; REPEAT(0..={DV - 2}) {{ BREAD r0 @B i+2; PUSH m0 r0; CALL &add {C} }} "
          f"MOVE push(m0) @A[i]; " + F("mul sub") + f" CALL &sq {C} POP r0 m0; BWRITE @S $cr+=1 r0; BWRITE @B 0 r0; "
          f"MOVE push(m0) z24; REPEAT(0..={DV - 1}) {{ " + F("b0 mul") + f" BREAD r0 @B {DV}-i; PUSH m0 r0; CALL &add {C} }} "
          + F("b0 mul add") + " }"]
    M += check("claimz") + [F("!claimz")]
    if done():
        return pg.source(), {}

    # 3: the opened values, and theta
    M.append("# opened values")
    M += absorb_exts(NV, slot["val"]) + [f"CALL &sq {C} " + F("!theta")]
    if done():
        return pg.source(), {}

    # 4: the permutation's constraints and its outputs
    M.append("# permutation")
    M += [f"PUSHFRONT @RC r12; REPEAT(0..=1) {{ SLICE bytes[i] r0 PROGRAM @d[{spans['rc']}..{spans['rc'] + 4 * SBOXES}]; "
          f"REPEAT(0..={SBOXES // 2 - 1}) {{ SLICE bytes[i] r1 r0 0 8; PUSHFRONT @RC r1; }} }}"]
    for t in range(3):
        M.append(seek("cv", slot["val"] - 1) + f" REPEAT(0..=7) {{ BREAD r0 @S $cv+=1; SLICE bytes r0 r0 {8 * t} 8; PUSH @Stw r0; }}")
    full = f"REPEAT(0..={HALF_FULL - 1}) {{ REPEAT(0..=7) {{ CALL &sb1 {C} }} CALL &lin3 {C} }}"
    M += [seek("csb", slot["val"] + sb0 - 1) + " " + seek("ccons", slot["sc"] - 1), f"CALL &lin3 {C}", full,
          f"REPEAT(0..={PARTIAL - 1}) {{ REPEAT(0..=0) {{ CALL &sb1 {C} }} CALL &intl3 {C} }}", full,
          seek("cq", slot["pout"] - 1) + " REPEAT(0..=7) { " + get3 + "JOIN r0 r0 r1 r2; BWRITE @S $cq+=1 r0; }"]
    if done():
        return pg.source(), {}

    # 5: the claim for the opening: the opened values by powers of theta
    M.append("# claim")
    M += [f"REPEAT(0..={len(dataq) // (OPC * 10 // 8) - 1}) {{ SLICE bytes[i] r0 PROGRAM @d[{spans['q']}..{spans['q'] + OPC * 10 // 8}]; "
          f"REPEAT(0..={OPC - 1}) {{ SLICE bits[i] r1 r0 0 10 PAD 8; PUSH @Q r1; }} }} " + seek("ct", slot["tmp"] - 1),
          blocks("d1", data1), "MOVE push(m0) z24; " + seek("cv", slot["val"] + NC)]
    for gap, count in runs:
        M.append(f"REPEAT(0..={count - 1}) {{ " + F(("@theta" if gap == 1 else f"@pw{gap}") + " mul cv-=1 add") + " }")
    M += [F("@sn add")] + check("claim")
    if done():
        return pg.source(), {}

    # 6: the opening's rounds
    M.append(seek("cp", slot["pt"] - 1))
    for i in range(R):
        k, Q, depth, final = ks[i], Qs[i], wp.depth(i), i == R - 1
        M.append(f"# opening, round {i}")
        low, start = depth - wp.top(i), sum(ks[:i])
        M.append(f"REPEAT(0..={k - 1}) {{ CALL &sfold {C} }}")
        M.append(seek("ca", slot["pt"] + start - 1) + f" CALL &mono {C}")
        if final:
            M += absorb_exts(1 << mf, slot["fin"]) + [work(wp.qpow(i)) + " PUSH @K r11;"]
        else:
            thr = 1 << 64 - wp.qpow(i)
            M.append(f"CALL &rnd ARGS 0x{thr.to_bytes((thr.bit_length() + 7) // 8, 'big').hex()} CLOBBER;")
        nwords = 1 << k
        if i == 0:                                              # a leaf of words: one sum, read in pieces
            piece = nwords if nwords <= 31 else 16
            assert nwords % piece == 0
            pieces = nwords // piece
            lf = (f"CALL &lbeg {C} REPEAT(0..={pieces - 1}) {{ READ r9 {8 * piece}; PUSH @K r9; "
                  f"REPEAT(0..={piece - 1}) {{ CALL &lp {C} }} }} CALL &lend {C}")
        else:                                                   # a leaf of elements: every first coordinate, then
            assert nwords <= 31                                 # every second, every third
            lf = (f"REPEAT(0..=2) {{ READ r9 {8 * nwords}; PUSH @K r9; CALL &lbeg {C} REPEAT(0..={nwords - 1}) {{ CALL &lp {C} }} "
                  f"CALL &lend {C} }} " + F("xmul add xmul add"))
            pieces = 3
        pops = " ".join(f"POP r{t} @K;" for t in reversed(range(pieces)))
        lf = f"{lf} {pops} HASH r0 {D} {' '.join(f'r{t}' for t in range(pieces))};"
        if i and sum(ks[j] == k for j in range(1, R)) > 1:
            if f"lf{k}" not in pg.routines:
                pg.routine(f"lf{k}", lf)
            lf = f"CALL &lf{k} {C}"
        body = (f"CALL &qh {C} SLICE bits r10 r0 {64 - depth} {depth} PAD 8; {lf} "
                f"CONST r5 {word(gl.root(depth))}; CALL &zpow {C} ")
        if low:
            body += f"REPEAT(0..={low - 1}) {{ CALL &pst {C} }} "
        if final:                                               # the final polynomial at the query's point
            body += (f"CALL &mins {C} " + seek("cf", slot["fin"] + (1 << mf)) + f" CALL &lbeg {C} "
                     f"REPEAT(0..={(1 << mf) - 1}) {{ CALL &hst {C} }} CALL &lend {C} POP r0 m0; POP r1 m0; VERIFY_EQUAL r0 r1;")
        else:
            body += f"CALL &qt {C}"
        M += [f"REPEAT(0..={Q - 1}) {{ {body} }}",
              f"REPEAT(0..={wp.top(i) - 1}) {{ CALL &mlv {C} }}" if wp.top(i) else "", f"CALL &mrt {C}"]
    if mf:
        M.append("# final sumcheck")
        M.append(f"REPEAT(0..={mf - 1}) {{ READ r9 48; HASH r11 32 r11 r9; CALL &ssb {C} }}")
    M += check("last")
    if done():
        return pg.source(), {}

    # 7: the weight's terms: each coefficient times eq(powers of its point, the rest of the sumcheck's point)
    M.append("# weight terms")
    M.append("MOVE push(m0) z24;")
    for i in reversed(range(R - 1)):
        st, L = slot["pt"] + sum(ks[:i + 1]), m - sum(ks[:i + 1])
        M += [f"REPEAT(0..={Qs[i] - 1}) {{ CALL &tget {C} {seek('cp', st - 1)} REPEAT(0..={L - 1}) {{ CALL &tsq {C} }} CALL &add {C} }}",
              f"CALL &tget {C} {seek('cp', st - 1)} REPEAT(0..={L - 1}) {{ CALL &tso {C} }} CALL &add {C}"]
    M += check("terms")
    if done():
        return pg.source(), {}

    # 8: the constraints at the zerocheck's point, by powers of lam, against its claim
    M.append("# constraints")
    M += [blocks("d2", data2), "MOVE push(m0) z24; " + seek("cc", slot["sc"] + 3 * ntri),
          f"REPEAT(0..={ntri - 1}) {{ " + F("@lam mul cc-=1 xmul cc-=1 add xmul cc-=1 add add") + " }",
          f"REPEAT(0..={nw_ - 1}) {{ " + F("@lam mul cc-=1 add") + " }"]
    M += check("value") + [F("@claimz sub") + " POP r0 m0; VERIFY_EQUAL r0 z24;"]
    if done():
        return pg.source(), {}

    # 9: the weight at the opening's point, and the final check
    M.append("# final check")
    M += [F("@same @nx") + " " + seek("cr", slot["rho"] - 1) + " " + seek("cp", slot["pt"] - 1),
          f"REPEAT(0..={n - 1}) {{ " + F("cr+=1 cp+=1 mul b0! dup cr b0 sub mul b1! cp b0 sub mul swap "
                                           "@one cr sub cp sub b0 add b0 add mul add b1") + " }",
          F("add add"),
          seek("cf", slot["fin"] - 1) + f" REPEAT(0..={(1 << mf) - 1}) {{ BREAD r0 @S $cf+=1; BWRITE @A i r0; }} "
          + seek("ca", slot["pt"] + sum(ks) - 1)]
    for l in range(mf):
        M.append(f"BREAD r0 @S $ca+=1; BWRITE @B 3 r0; REPEAT(0..={(1 << (mf - l - 1)) - 1}) {{ CALL &fst {C} }}")
    M.append("MOVE push(m0) @A[0]; " + F("mul sub") + " POP r0 m0; VERIFY_EQUAL r0 z24;")
    info = dict(nodes=tr["nodes"], codes=(len(code1), len(code2)), data=len(data1) + len(data2) + len(dataq) + len(rcb),
                temps=dag.temps, slots=NS, stack=dag.deepest, pool=len(pool), routines=len(pg.routines))
    return (f"BUDGET {budget}CU;\n" if budget else "") + pg.source(), info


def stream(lay, cs: Consts, proof: dict, wp) -> bytes:
    """The proof and the constants as the program reads them."""
    def le(*elems): return b"".join(x.to_bytes(8, "little") for e in elems for x in e)
    pf, R = proof["opening"], wp.rounds
    out = [sg.packed(lay, cs), pf.roots[0], *[le(*msg) for msg in proof["sumcheck"]], le(*proof["cells"], *proof["next"])]
    for i in range(R):
        for t, msg in enumerate(pf.sumcheck[i]):
            out += [le(*msg)] + ([pf.fold_nonces[i][t]] if wp.fold_pow else [])
        out += [le(*pf.final_coeffs)] if i == R - 1 else [pf.roots[i + 1], le(*pf.ood[i])]
        out += [pf.nonces[i]] if wp.query_pow else []
        for q in range(wp.queries[i]):
            out += [sg.words(pf.leaves[i][q]), *pf.paths[i][q]]
        out += pf.paths[i][-1]
    return b"".join(out + [le(*msg) for msg in pf.final_sumcheck])
