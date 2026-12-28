"""The last circuit's verifier as Tapleaf 0xC2 Script: source for `gsr build`.

The Script does what argument.verify does: the transcript, the zerocheck, the public columns at its point, the
constraints, the batched claim, the WHIR opening (whir.open_verify) and the weight polynomial at its point.

The arithmetic around the opening is mostly not written by hand. The Python verifier's own functions
(circuit.public with the tie's value, Pub.at, circuit.constraints, argument.powers, batch, weight_at) run once on symbolic values, which
records every field operation; the record is written out as straight-line code. The parts that repeat are loops
written here: the zerocheck's rounds, the permutation's rounds, the two Horner sums, the weight's rows, and the
whole opening.

A value of the extension field is one number with its three coefficients in 160-bit lanes, reduced only when a
bound kept here says it must be (the kernels are zisk/verifier/packed.py of the verifier repository).
"""
from __future__ import annotations

import hashlib
import importlib.util
import sys
from collections import Counter
from contextlib import contextmanager
from pathlib import Path

import argument
import circuit
import gl
import whir
from circuit import Layout, Consts, Ext, constraints, public
from gl import P, ZERO, ONE, SBOXES, RC_FULL, RC_PART, DIAG, HALF_FULL, PARTIAL

REPO = Path(__file__).resolve().parents[2]


def load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


load("goldilocks", REPO / "zisk/verifier/goldilocks.py")
pk = load("zpacked", REPO / "zisk/verifier/packed.py")

LIMIT = 1 << pk.BARRETT_BITS            # lanes below this can be reduced
R3 = pk.REDUCED                         # a reduced lane is below 3 p
ENTRY = 1 << 68                         # lanes of a value stored for the Horner sums
SUBK = [(s, P << s) for s in (2, 12, 74)]
STATE = 48 << 64                        # lanes after the external matrix on canonical cells
D = argument.D


def pack(e) -> int: return pk.pack(e)
def num(n: int) -> bytes: return n.to_bytes((n.bit_length() + 7) // 8, "little")
def words(elems) -> bytes: return b"".join(x.to_bytes(8, "little") for x in elems)


def text(ops) -> str:
    """Instructions of the repository's macros as `gsr` writes them."""
    out = []
    for o in ops:
        if isinstance(o, tuple):
            out += [text(o[1])] * (o[0] if isinstance(o[0], int) else 1)
        elif isinstance(o, int):
            out.append(str(o))
        elif isinstance(o, (bytes, bytearray)):
            out.append("0x" + bytes(o).hex())
        else:
            out.append(o)
    return " ".join(out)


# ------------------------------------------------------------------ recording the verifier's arithmetic
class Node:
    __slots__ = ("id", "op", "args", "val")


class Tracer:
    def __init__(self):
        self.memo = {}

    def node(self, op: str, *args) -> Node:
        key = (op,) + tuple(a.id if isinstance(a, Node) else ("c", a) for a in args)
        if key not in self.memo:
            n = Node()
            n.id, n.op, n.args, n.val = len(self.memo), op, args, None
            self.memo[key] = n
        return self.memo[key]


T: Tracer = None


class S:
    """A base-field value known only when the script runs. Never equal to a constant."""
    def __init__(self, node): self.node = node
    def __add__(self, c): return S(T.node("saddc", self.node, c % P)) if c % P else self
    __radd__ = __add__
    def __mod__(self, m): return self
    def __eq__(self, o): return isinstance(o, S) and o.node is self.node
    def __hash__(self): return hash(("S", self.node.id))
    def __lt__(self, o): return isinstance(o, S) and self.node.id < o.node.id
    def __gt__(self, o): return not isinstance(o, S) or self.node.id > o.node.id


class E(tuple):
    """An extension-field value known only when the script runs; its words, if it is read from the witness."""
    def __new__(cls, node, parts=()):
        self = super().__new__(cls, parts)
        self.node = node
        return self
    def __eq__(self, o): return isinstance(o, E) and o.node is self.node
    def __ne__(self, o): return not self == o
    def __hash__(self): return hash(("E", self.node.id))
    def __lt__(self, o): return isinstance(o, E) and self.node.id < o.node.id
    def __gt__(self, o): return not isinstance(o, E) or self.node.id > o.node.id


def t_add(a, b):
    sa, sb = isinstance(a, E), isinstance(b, E)
    if not sa and not sb:
        return gl.e_add(a, b)
    if sa and sb:
        x, y = sorted((a.node, b.node), key=lambda n: n.id)
        return E(T.node("add", x, y))
    if sb:
        a, b = b, a
    return a if tuple(b) == ZERO else E(T.node("add", a.node, tuple(b)))


def t_sub(a, b):
    sa, sb = isinstance(a, E), isinstance(b, E)
    if not sa and not sb:
        return gl.e_sub(a, b)
    if not sb:
        return t_add(a, gl.e_sub(ZERO, b))
    if sa and a.node is b.node:
        return ZERO
    return E(T.node("sub", a.node if sa else tuple(a), b.node))


def elem(v):
    """A constant given by its three words: one value if they are read in a row."""
    if isinstance(v, E) or not any(isinstance(x, S) for x in v):
        return v
    n = [x.node for x in v if isinstance(x, S)]
    if len(n) == 3 and all(x.op == "word" and x.args == (n[0].args[0], n[0].args[1] + 8 * i) for i, x in enumerate(n)):
        return E(T.node("wit", *n[0].args))
    return t_add(t_lift(v[0]), t_x(t_add(t_lift(v[1]), t_x(t_lift(v[2])))))


def t_mul(a, b):
    a, b = elem(a), elem(b)
    sa, sb = isinstance(a, E), isinstance(b, E)
    if not sa and not sb:
        return gl.e_mul(a, b)
    if sa and sb:
        x, y = sorted((a.node, b.node), key=lambda n: n.id)
        return E(T.node("mul", x, y))
    if sb:
        a, b = b, a
    b = tuple(b)
    if b == ZERO:
        return ZERO
    if b[1] == b[2] == 0:
        return t_scale(b[0], a)
    return E(T.node("mul", a.node, b))


def t_scale(c, a):
    sa = isinstance(a, E)
    if isinstance(c, S):
        if not sa and tuple(a) == ZERO:
            return ZERO
        return E(T.node("scale", a.node if sa else tuple(a), c.node))
    c %= P
    if not sa:
        return gl.e_scale(c, a)
    if c == 0:
        return ZERO
    if c == 1:
        return a
    if c == P - 1:
        return t_sub(ZERO, a)
    return E(T.node("scale", a.node, c))


def t_x(a): return E(T.node("xmul", a.node)) if isinstance(a, E) else gl.e_x(a)
def t_lift(a): return E(T.node("lift", a.node)) if isinstance(a, S) else gl.lift(a)


@contextmanager
def tracing(tracer: Tracer, **others):
    """Run the verifier's functions on symbolic values. others: module functions to replace meanwhile, as
    module_name=function."""
    global T
    T, saved = tracer, []
    fns = dict(e_add=t_add, e_sub=t_sub, e_mul=t_mul, e_scale=t_scale, e_x=t_x, lift=t_lift)
    for m in (circuit, argument, whir):
        for name, f in fns.items():
            if hasattr(m, name):
                saved.append((m, name, getattr(m, name)))
                setattr(m, name, f)
    for key, f in others.items():
        m, name = {"c": circuit, "a": argument}[key[0]], key[2:]
        saved.append((m, name, getattr(m, name)))
        setattr(m, name, f)
    try:
        yield
    finally:
        for m, name, f in reversed(saved):
            setattr(m, name, f)
        T = None


# ------------------------------------------------------------------ writing the record as code
class Val:
    __slots__ = ("name", "bound", "plain")

    def __init__(self, name: str, bound: int, plain: bool = False):
        self.name, self.bound, self.plain = name, bound, plain     # plain: a number, not three lanes


def lit(e: tuple) -> Val:
    return Val(str(pack(e)), max(e) + 1)


class Emit:
    """Straight-line code for recorded values, each written where it is first needed. A value's bound is an
    exclusive bound on its lanes; a value is reduced before an operation that could overflow."""

    def __init__(self, lines: list):
        self.lines, self.k, self.red, self.ops = lines, 0, {}, Counter()

    def new(self) -> str:
        self.k += 1
        return f"v{self.k}"

    def op(self, operands: list, code: str, bound: int, plain: bool = False) -> Val:
        v = Val(self.new(), bound, plain)
        self.lines.append(f"{v.name} = {' '.join(operands)} : {code}")
        return v

    def call(self, sub: str, operands: list, bound: int) -> Val:
        v = Val(self.new(), bound)
        self.lines.append(f"{v.name} = {sub}({', '.join(operands)})")
        self.ops[sub] += 1
        return v

    def reduced(self, v: Val) -> Val:
        if v.bound <= R3:
            return v
        assert v.bound <= LIMIT, v.bound.bit_length()
        if v.name not in self.red:
            self.red[v.name] = self.call("red", [v.name], R3)
        return self.red[v.name]

    def fit(self, v: Val, limit: int) -> Val:
        return v if v.bound <= limit else self.reduced(v)

    def arg(self, a) -> Val:
        return self.val(a) if isinstance(a, Node) else lit(a)

    def val(self, n: Node) -> Val:
        if n.val is None:
            n.val = self.make(n)
        return n.val

    def make(self, n: Node) -> Val:
        op, a = n.op, n.args
        if op == "word":
            return self.op([a[0]], f"{a[1]} 8 SUBSTR" if a[1] else "8 LEFT", 1 << 64, True)
        if op == "saddc":
            w = self.val(a[0])
            return self.op([w.name, str(a[1])], "ADD", w.bound + a[1], True)
        if op == "wit":
            t = self.op([a[0]], f"{a[1]} 24 SUBSTR" if a[1] else "24 LEFT", 0)
            return self.call("spread", [t.name], 1 << 64)
        if op == "ent":
            return self.op([a[0]], f"{a[1]} 60 SUBSTR" if a[1] else "60 LEFT", P)
        if op == "lift":
            return self.val(a[0])
        if op == "add":
            x, y = self.arg(a[0]), self.arg(a[1])
            while x.bound + y.bound > LIMIT:
                if x.bound >= y.bound:
                    x = self.reduced(x)
                else:
                    y = self.reduced(y)
            return self.op([x.name, y.name], "ADD", x.bound + y.bound)
        if op == "sub":
            y = self.fit(self.val(a[1]), SUBK[-1][1])
            s, k = next((s, k) for s, k in SUBK if y.bound <= k)
            x = self.fit(self.arg(a[0]), LIMIT - k)
            return self.call(f"sub{s}", [y.name, x.name], x.bound + k)
        if op == "mul":
            x, y = self.arg(a[0]), self.arg(a[1])
            while x.bound * y.bound > pk.EXT_PRODUCT:
                if x.bound >= y.bound:
                    x = self.reduced(x)
                else:
                    y = self.reduced(y)
            return self.call("emul", [x.name, y.name], R3)
        if op == "scale":
            x = self.arg(a[0])
            c = self.val(a[1]) if isinstance(a[1], Node) else Val(str(a[1]), a[1] + 1, True)
            assert c.plain
            if x.bound * c.bound > LIMIT:
                x = self.reduced(x)
            self.ops["scale"] += 1
            return self.op([x.name, c.name], "MUL", x.bound * c.bound)
        if op == "xmul":
            x = self.fit(self.val(a[0]), LIMIT // 2)
            return self.call("xmul", [x.name], 2 * x.bound)
        raise ValueError(op)


# ------------------------------------------------------------------ the kernels and the loops' bodies
def peel(size: int) -> str:
    return f"DUP {size} LEFT SWAP SIZE {size} SUB RIGHT"


def kernels(n: int) -> list:
    ones = "1 160 LSHIFT 1 ADD 160 LSHIFT 1 ADD"              # 1 in every lane
    lines = [
        "sub emul(a, b) -> r:", f"    r = a b : {text([pk.EXT_MUL])}",
        "sub red(a) -> r:", f"    r = a : {text([pk.BARRETT])}",
        "sub canon(a) -> r:", f"    r = a : DUP 20 LEFT {P} MOD OVER 20 20 SUBSTR {P} MOD 160 LSHIFT ADD SWAP 40 20 "
                              f"SUBSTR {P} MOD 320 LSHIFT ADD",
        "sub xmul(a) -> r:", "    r = a : 160 LSHIFT DUP 480 RSHIFT DUP 480 LSHIFT ROT SWAP SUB OVER 160 LSHIFT ADD ADD",
        "sub spread(w) -> r:", f"    r = w : {text([pk.SPREAD])}",
        "sub chal(s) -> r:", f"    r = s : DUP 10 LEFT {P} MOD OVER 10 10 SUBSTR {P} MOD 160 LSHIFT ADD SWAP 20 10 "
                             f"SUBSTR {P} MOD 320 LSHIFT ADD",
        "sub push(v, blob) -> res:", "    res = v blob : SWAP 1 480 LSHIFT ADD 60 LEFT SWAP CAT",
        "fn rc(e):", f"    = e : {ones} {(1 << 64) - P} MUL ADD 64 RSHIFT {ones} AND 0 NUMEQUALVERIFY",
    ]
    for s, k in SUBK:
        lines += [f"sub sub{s}(y, x) -> r:", f"    r = y x : {ones} {P} MUL {s} LSHIFT ADD SWAP SUB"]
    for size in (8, 24, 60):
        lines += [f"sub peel{size}(b) -> e, rest:", f"    e rest = b : {peel(size)}"]
    # the permutation: one S-box (its round constant and cell come off two lists, its constraint goes onto a
    # third), the external matrix and the internal matrix
    assert (STATE + P) ** 2 <= pk.EXT_PRODUCT and max(STATE, R3) * (1 << 64) + 8 * max(STATE, R3) <= LIMIT
    s8 = [f"s{i}" for i in range(8)]
    lines += [
        "sub sbox(s, rcs, sbc, cons) -> c, rcs2, sbc2, cons2:",
        f"    k rcs2 = rcs : {peel(8)}",
        f"    w sbc2 = sbc : {peel(24)}",
        "    c = spread(w)",
        "    x = s k : ADD",
        "    x2 = emul(x, x)",
        "    x4 = emul(x2, x2)",
        "    x6 = emul(x4, x2)",
        "    x7 = emul(x6, x)",
        "    d = sub2(x7, c)",
        "    cons2 = push(d, cons)",
        "sub m4(a, b, d, e) -> o0, o1, o2, o3:",
        "    t0 = a b : ADD",
        "    t1 = d e : ADD",
        "    t2 = t1 b : 2 MUL ADD",
        "    t3 = t0 e : 2 MUL ADD",
        "    o3 = t3 t1 : 4 MUL ADD",
        "    o1 = t2 t0 : 4 MUL ADD",
        "    o0 = t3 o1 : ADD",
        "    o2 = t2 o3 : ADD",
        f"sub ext8({', '.join(s8)}) -> {', '.join(f'r{i}' for i in range(8))}:",
        "    a0, a1, a2, a3 = m4(s0, s1, s2, s3)",
        "    b0, b1, b2, b3 = m4(s4, s5, s6, s7)",
        *[f"    r{i} = b{i} a{i} : 2 MUL ADD" for i in range(4)],
        *[f"    r{4 + i} = a{i} b{i} : 2 MUL ADD" for i in range(4)],
        f"sub int8({', '.join(s8)}) -> {', '.join(f'r{i}' for i in range(8))}:",
        f"    t = {' '.join(s8)} : {' '.join(['ADD'] * 7)}",
    ]
    for i in range(8):
        lines += [f"    u{i} = t s{i} : {DIAG[i]} MUL ADD", f"    r{i} = red(u{i})"]
    # one round of the zerocheck: the coefficients 1 .. D of the round polynomial, canonical
    lines += [
        "sub round(claim, st, ts, rhos, msg) -> claim2, st2, ts2, rhos2:",
        f"    = msg : SIZE {24 * D} NUMEQUALVERIFY DROP",
        "    ts2 = ts : SHA256",
        "    tau = chal(ts2)",
        "    st2 = st msg : CAT SHA256 SHA256",
        "    rho = chal(st2)",
    ]
    for j in range(1, D + 1):
        lines += [f"    m{j} = msg : {24 * (j - 1)} 24 SUBSTR" if j > 1 else "    m1 = msg : 24 LEFT",
                  f"    a{j} = spread(m{j})", f"    rc(a{j})"]
    lines += [f"    rest = {' '.join(f'a{j}' for j in range(1, D + 1))} : {' '.join(['ADD'] * (D - 1))}",
              "    t0 = sub2(emul(tau, rest), claim)",
              f"    h{D} = a{D}"]
    for j in range(D - 1, 0, -1):
        lines.append(f"    h{j} = emul(h{j + 1}, rho) a{j} : ADD")
    lines += ["    claim2 = emul(h1, rho) t0 : ADD",
              "    rhos2 = rhos rho : 1 480 LSHIFT ADD 60 LEFT CAT"]
    assert n * 7 * P < LIMIT                                   # the claim grows by less than 7 p a round
    # a step of the sum of the opened values, a triple of constraints, a row of the weight
    lines += [
        "sub bstep(acc, m, cb) -> acc2, cb2:",
        "    w cb2 = cb : DUP 24 RIGHT SWAP SIZE 24 SUB LEFT",
        "    e = spread(w)",
        "    rc(e)",
        "    acc2 = emul(acc, m) e : ADD",
        "sub triple(acc, lam, cons) -> acc2, cons2:",
        f"    t2 c1 = cons : {peel(60)}",
        f"    t1 c2 = c1 : {peel(60)}",
        f"    t0 cons2 = c2 : {peel(60)}",
        "    u = t1 xmul(t2) : ADD",
        "    y = t0 xmul(u) : ADD",
        "    acc2 = emul(acc, lam) y : ADD",
        "sub wstep(same, nx, a, b) -> same2, nx2:",
        "    ab = emul(a, b)",
        "    f = ab : DUP ADD 1 ADD",
        "    s = a b : ADD",
        "    same2 = emul(same, sub2(s, f)) emul(nx, sub2(ab, b)) : ADD",
        "    nx2 = emul(nx, sub2(ab, a))",
    ]
    return lines


# ------------------------------------------------------------------ the opening
PAD = "1 480 LSHIFT ADD 60 LEFT"          # a value as the 60 bytes of a list's entry


def entry(e) -> str: return "0x" + pack(e).to_bytes(60, "little").hex()


def opening_kernels(wp, H) -> list:
    D = H.digest_bytes
    cut = "" if D == 32 else f" {D} LEFT"
    kmax = max(wp.ks)
    # lanes: a leaf's fold before its reduction, the final polynomial at a point, the claim between rounds
    assert 7 * (R3 << (64 + kmax)) <= SUBK[-1][1] and (1 << (128 + wp.m_final)) <= LIMIT
    assert (3 * max(wp.queries) + 12) * R3 * P <= pk.EXT_PRODUCT and wp.ood == 1 and wp.multi
    lines = []
    for name, grind in (("sstep", 0), ("sstepg", wp.fold_pow)):
        # one sumcheck step: the message (and its nonce) off a list, the challenge onto the point
        if name == "sstepg" and not grind:
            continue
        lines += [f"sub {name}(claim, st, pts, sc) -> claim2, st2, pts2, sc2:",
                  f"    m sc2 = sc : {peel(48 + (whir.NONCE if grind else 0))}",
                  "    sa = st m : 48 LEFT CAT SHA256"]
        if grind:
            lines += [f"    sn = sa m : 48 {whir.NONCE} SUBSTR CAT SHA256", f"    = sn : 8 LEFT {64 - grind} RSHIFT 0 NUMEQUALVERIFY"]
        lines += [f"    st2 = {'sn' if grind else 'sa'} : SHA256",
                  "    a = chal(st2)",
                  "    w0 = m : 24 LEFT",
                  "    w2 = m : 24 24 SUBSTR",
                  "    c0 = spread(w0)",
                  "    c2 = spread(w2)",
                  "    rc(c0)",
                  "    rc(c2)",
                  "    t = c0 c2 : SWAP 2 MUL ADD",
                  "    c1 = sub2(t, claim)",                       # claim - 2 c0 - c2
                  "    u = emul(a, c2) c1 : ADD",
                  "    claim2 = emul(a, u) c0 : ADD",              # below 3 p + 2^64
                  f"    pts2 = pts a : {PAD} CAT"]
    lines += [
        # the monomials of a round's challenges: one of those so far, times the next challenge
        "sub mstep(more, cur, a) -> more2, cur2:",
        f"    e cur2 = cur : {peel(60)}",
        f"    more2 = more emul(e, a) : {PAD} CAT",
        *multi_kernels(wp, D, cut),
        "sub level(h, j, z, w, pa) -> h2, j2, z2, w2, pa2:",
        f"    sib pa2 = pa : {peel(D)}",
        "    bit = j : 2 MOD",
        "    j2 = j : 1 RSHIFT",
        "    l, r = h, sib",
        "    zz = z",
        "    if bit:",
        "        l, r = r, l",
        f"        zz = zz w : MUL {P} MOD",
        "    z2 = zz",
        f"    h2 = l r : CAT SHA256{cut}",
        f"    w2 = w : DUP MUL {P} MOD",
        # the query's point times the level's root of unity where the index's bit is set
        "sub zstep(j, z, w) -> j2, z2, w2:",
        "    bit = j : 2 MOD",
        "    j2 = j : 1 RSHIFT",
        "    zz = z",
        "    if bit:",
        f"        zz = zz w : MUL {P} MOD",
        "    z2 = zz",
        f"    w2 = w : DUP MUL {P} MOD",
        # a word of a leaf, below p, times its monomial
        "sub lword(acc, mm, leaf) -> acc2, mm2, leaf2:",
        f"    e mm2 = mm : {peel(60)}",
        f"    w leaf2 = leaf : {peel(8)}",
        f"    = w : {(1 << 32) - 1} ADD 64 RSHIFT 0 NUMEQUALVERIFY",
        "    acc2 = acc e w : MUL ADD",
        # a term of the final polynomial at a query's point
        "sub hstep(acc, zz, cur, z) -> acc2, zz2, cur2:",
        f"    c cur2 = cur : {peel(60)}",
        "    acc2 = acc c zz : MUL ADD",
        f"    zz2 = zz z : MUL {P} MOD",
        # a level of the final polynomial's fold
        "sub fstep(cur, nx, b) -> cur2, nx2:",
        f"    x c1 = cur : {peel(60)}",
        f"    y cur2 = c1 : {peel(60)}",
        f"    nx2 = nx emul(b, y) x : ADD {PAD} CAT",
        # a factor of eq(powers of z, point): 1 - z - p + 2 z p, for a query's point and for an out-of-domain one
        "sub qterm(acc, z, pp) -> acc2, z2, pp2:",
        f"    p pp2 = pp : {peel(60)}",
        f"    f = p z : DUP 2 MUL {P - 1} ADD ROT MUL SWAP {P + 1} SWAP SUB ADD",
        "    acc2 = emul(acc, red(f))",
        f"    z2 = z : DUP MUL {P} MOD",
        "sub oterm(acc, zz, pp) -> acc2, zz2, pp2:",
        f"    p pp2 = pp : {peel(60)}",
        "    x = emul(zz, p) : 2 MUL 1 ADD",
        "    y = zz p : ADD",
        "    acc2 = emul(acc, sub2(y, x))",
        "    zz2 = emul(zz, zz)",
    ]
    return lines


END = 0xffffffff                        # the multiproof's list ends in this index, above every query's


def multi_kernels(wp, D: int, cut: str) -> list:
    """whir.multi_levels in Script. A list holds entries of a 4-byte index and a node, sorted by index and ended
    by END. minsert puts a query's node after the entries whose index is no larger; mlevel replaces the list by
    the parents, pairing an entry with the next where that is its sibling and else taking the sibling from the
    multiproof sb; mroot checks that every entry left is the root."""
    Q, size = max(wp.queries), 4 + D
    return [
        "sub minsert(ml, j, h) -> ml2:",
        "    n = : 0",
        f"    repeat {Q}:",
        "        nj = ml n : 4 SUBSTR",
        "        c = nj j : LESSTHANOREQUAL",
        "        if c:",
        f"            n = n : {size} ADD",
        "    pre = ml n : LEFT",
        "    post = ml n : SWAP SIZE ROT SUB RIGHT",
        "    e = h j : 1 32 LSHIFT ADD 4 LEFT SWAP CAT",
        "    ml2 = pre e post : CAT CAT",
        "sub mlevel(ml, sb) -> ml2, sb2:",
        "    up = : 0",
        "    rest = ml",
        f"    repeat {Q}:",
        f"        real = rest : 4 LEFT {END} LESSTHAN",
        "        if real:",
        f"            e rest = rest : {peel(size)}",
        "            j = e : 4 LEFT",
        f"            h = e : 4 {D} SUBSTR",
        "            nj = rest : 4 LEFT",
        "            pair = j nj : OVER 1 ADD NUMEQUAL SWAP 2 MOD NOT BOOLAND",
        "            if pair:",                                 # the next entry is the sibling
        f"                f rest = rest : {peel(size)}",
        f"                p = h f : 4 {D} SUBSTR CAT SHA256{cut}",
        "            else:",
        f"                sib sb = sb : {peel(D)}",
        "                l, r = h, sib",
        "                odd = j : 2 MOD",
        "                if odd:",
        "                    l, r = r, l",
        f"                p = l r : CAT SHA256{cut}",
        "            up = up j p : SWAP 1 RSHIFT 1 32 LSHIFT ADD 4 LEFT SWAP CAT CAT",
        f"    ml2 = up : 0x{END:08x} CAT",
        "    sb2 = sb",
        "    drop rest",
        "fn mroot(ml, top):",
        "    rest = ml",
        f"    repeat {Q}:",
        f"        real = rest : 4 LEFT {END} LESSTHAN",
        "        if real:",
        f"            e rest = rest : {peel(size)}",
        f"            = e top : SWAP 4 {D} SUBSTR EQUALVERIFY",
        "    drop rest",
    ]


def opening(L: list, wp, H, real: bool) -> list:
    """whir.open_verify up to its last check, on `claim` (lanes below 3 p), the state `st` and the commitment
    `top0`. Leaves the point `pts`, the claim, the final polynomial's fold `ff` and the weight's terms `ws`.
    Returns the inputs it reads."""
    D, R, m, mf = H.digest_bytes, wp.rounds, wp.m, wp.m_final
    cut = "" if D == 32 else f" {D} LEFT"
    step = 48 + (whir.NONCE if wp.fold_pow else 0)
    ins, start = [], 0
    L += ["pts = : 0"] + ([] if real else ["fd = : 0"])
    for i in range(R):
        k, Q, depth, final = wp.ks[i], wp.queries[i], wp.depth(i), i == R - 1
        top, low = wp.top(i), wp.depth(i) - wp.top(i)
        leafb, lanes = (8 if i == 0 else 24) << k, 1 if i == 0 else 3
        ins += [f"sc{i}:{step * k}", f"lv{i}:{leafb * Q}"] + [f"pa{i}:{Q * low * D}"] * (low > 0) + [f"pm{i}"]  # paths below the top, its multiproof
        # the sumcheck, and the monomials of its challenges
        L += [f"= sc{i} : SIZE {step * k} NUMEQUALVERIFY DROP",
              f"sc = sc{i}",
              f"repeat {k}:", f"    claim, st, pts, sc = {'sstepg' if wp.fold_pow else 'sstep'}(claim, st, pts, sc)",
              "drop sc",
              f"al = pts : {60 * start} {60 * k} SUBSTR",
              f"mono = : {entry(ONE)}"]
        for l in range(k):
            L += ["a, al = peel60(al)", "cur = mono", "more = : 0", f"repeat {1 << l}:", "    more, cur = mstep(more, cur, a)",
                  "drop cur", "mono = mono more : CAT"]
        L.append("drop al")
        # the next commitment and the out-of-domain answer, or the final polynomial
        if final:
            ins.append(f"fin:{24 << mf}")
            L += [f"= fin : SIZE {24 << mf} NUMEQUALVERIFY DROP",
                  "st = st fin : CAT SHA256",
                  "fw = fin", "fc = : 0",
                  f"repeat {1 << mf}:", "    w, fw = peel24(fw)", "    c = spread(w)", "    rc(c)", f"    fc = fc c : {PAD} CAT",
                  "drop fw"]
        else:
            ins += [f"top{i + 1}:{D}", f"ood{i}:24"]
            L += [f"= top{i + 1} : SIZE {D} NUMEQUALVERIFY DROP",
                  f"st = st top{i + 1} : CAT SHA256 SHA256",
                  f"zo{i} = chal(st)",
                  f"= ood{i} : SIZE 24 NUMEQUALVERIFY DROP",
                  f"st = st ood{i} : CAT SHA256"]
        if wp.query_pow:
            ins.append(f"qn{i}:{whir.NONCE}")
            L += [f"= qn{i} : SIZE {whir.NONCE} NUMEQUALVERIFY DROP",
                  f"st = st qn{i} : CAT SHA256",
                  f"= st : 8 LEFT {64 - wp.qpow(i)} RSHIFT 0 NUMEQUALVERIFY"]
        if not final:
            L += ["sg = st : SHA256", f"gam{i} = chal(sg)", f"y0 = spread(ood{i})", "rc(y0)", f"g = gam{i} : 0 ADD",
                  "claim = claim emul(g, y0) : ADD", f"tq{i} = : 0"]
        # the queries: index, leaf, its path below the top, its place in the multiproof's list, point, fold
        below = [f"    path pa = pa : {peel(low * D)}",
                 f"    repeat {low}:", "        h, j, z, w, path = level(h, j, z, w, path)", "    drop path"] if low else []
        L += [f"= lv{i} : SIZE {leafb * Q} NUMEQUALVERIFY DROP"]
        L += [f"= pa{i} : SIZE {Q * low * D} NUMEQUALVERIFY DROP", f"pa = pa{i}"] if low else []
        L += [f"lv = lv{i}", f"ml = : 0x{END:08x}",
              f"for q in 0..{Q}:",
              f"    j = st q : 1 32 LSHIFT ADD 4 LEFT CAT SHA256 8 LEFT {1 << depth} MOD",
              f"    leaf lv = lv : {peel(leafb)}",
              f"    h = leaf : SHA256{cut}",
              "    z = : 1", f"    w = : {gl.root(depth)}",
              *below,
              "    ml = minsert(ml, j, h)",
              f"    repeat {top}:", "        j, z, w = zstep(j, z, w)",
              "    drop j", "    drop w"]
        for lane in range(lanes):
            L += ["    acc = : 0", "    mm = mono : 0 CAT", f"    repeat {1 << k}:", "        acc, mm, leaf = lword(acc, mm, leaf)",
                  "    drop mm", f"    f{lane} = acc"]
        L += ["    drop leaf"] + (["    u = f1 xmul(f2) : ADD", "    yu = f0 xmul(u) : ADD"] if lanes == 3 else ["    yu = f0"])
        if final:
            L += ["    acc = : 0", "    zz = : 1", "    cur = fc : 0 CAT",
                  f"    repeat {1 << mf}:", "        acc, zz, cur = hstep(acc, zz, cur, z)",
                  "    drop zz", "    drop cur",
                  "    d = canon(sub74(yu, acc))",
                  "    = d : 0 NUMEQUALVERIFY" if real else f"    fd = fd d : {PAD} CAT"]
        else:
            L += ["    y = red(yu)", f"    g = emul(g, gam{i})", "    claim = claim emul(g, y) : ADD",
                  f"    tq{i} = tq{i} g z : 1 64 LSHIFT ADD 8 LEFT SWAP {PAD} SWAP CAT CAT"]
        L += ["drop lv"] + ["drop pa"] * (low > 0) + [f"pm = pm{i}", f"repeat {top}:", "    ml, pm = mlevel(ml, pm)", f"mroot(ml, top{i})",
              "= pm : 0 EQUALVERIFY"]
        L += [] if final else ["drop g", "st = st : SHA256"]
        start += k
    # the final sumcheck and the final polynomial at its point
    if mf:
        ins.append(f"fsc:{48 * mf}")
        L += [f"= fsc : SIZE {48 * mf} NUMEQUALVERIFY DROP", "sc = fsc",
              f"repeat {mf}:", "    claim, st, pts, sc = sstep(claim, st, pts, sc)", "drop sc"]
    L += ["drop st", "cur = fc"]
    for l in range(mf):
        L += [f"b = pts : {60 * (start + l)} 60 SUBSTR", "nx = : 0",
              f"repeat {1 << (mf - l - 1)}:", "    cur, nx = fstep(cur, nx, b)", "drop cur", "cur = nx"]
    L += ["ff = cur", "ws = : 0"]
    # the weight's terms: each coefficient times eq(powers of its point, the rest of the sumcheck's point)
    start = 0
    for i in range(R - 1):
        start += wp.ks[i]
        L += [f"pt = pts : {60 * start} {60 * (m - start)} SUBSTR",
              f"acc = gam{i}", f"zz = zo{i}", "pp = pt",
              f"repeat {m - start}:", "    acc, zz, pp = oterm(acc, zz, pp)",
              "drop zz", "drop pp", "ws = ws acc : ADD",
              f"tq = tq{i}",
              f"repeat {wp.queries[i]}:",
              f"    e tq = tq : {peel(68)}",
              "    g = e : 60 LEFT", "    z = e : 60 8 SUBSTR", "    pp = pt : 0 CAT",
              f"    repeat {m - start}:", "        g, z, pp = qterm(g, z, pp)",
              "    drop z", "    drop pp", "    ws = ws g : ADD",
              "drop tq"]
    return ins


def offsets(lay: Layout) -> tuple:
    """Word offsets of the constants in their list (Consts.flat), by name, and the list's length."""
    off, w = {}, 0
    for name, count, width in Consts.fields(lay):
        off[name], w = w, w + count * width
    return off, w


def symbolic_consts(lay: Layout) -> Consts:
    off, _ = offsets(lay)
    def word(i): return S(T.node("word", "consts", 8 * i))
    def ext(i): return E(T.node("wit", "consts", 8 * i), (word(i), word(i + 1), word(i + 2)))
    def value(i, width): return word(i) if width == 1 else ext(i) if width == 3 else tuple(word(i + t) for t in range(width))
    vals = {name: [value(off[name] + width * k, width) for k in range(count)] for name, count, width in Consts.fields(lay)}
    return Consts(**{name: v[0] if name in circuit.SINGLE else v for name, v in vals.items()})


INIT = hashlib.sha256(b"last-circuit/v0").digest()


KEY, OUT = 4, 64            # ZisK's public values: the program's key (four words), then 64 output words of 32 bits


def packs(lay: Layout) -> bool:
    """Whether the public values are ZisK's: the witness then carries an output word in 4 bytes, not 8."""
    return lay.npub == KEY + OUT


def packed(lay: Layout, cs: Consts, slot: tuple = None) -> bytes:
    """The constants as the witness carries them; const_lines makes the words again. With a slot, the output's
    words and the constants after the public values only: the script supplies the key and the zero words."""
    flat = cs.flat(lay)
    if not packs(lay):
        return words(flat)
    key, out, rest = flat[:KEY], flat[KEY:KEY + OUT], flat[KEY + OUT:]
    nw = slot[1] // 4 if slot else OUT
    assert all(w < 1 << 32 for w in out) and not any(out[nw:]) and (slot is None or key == list(slot[0])), \
        "not a statement this script takes"
    return (b"" if slot else words(key)) + b"".join(w.to_bytes(4, "little") for w in out[:nw]) + words(rest)


def const_lines(lay: Layout, NW: int, slot: tuple) -> tuple:
    """(the witness item, the lines that make the constants' words from it). slot: (the program's key, its
    output's length in bytes) for a verifier slot's script (gsr-bridge docs/INTERFACE.md): the program is the one
    with this key, jd is the SHA-256 of its output, and every later output word is zero."""
    if not packs(lay):
        return f"consts:{8 * NW}", []
    nw = slot[1] // 4 if slot else OUT
    head, rest = 4 * nw + (0 if slot else 8 * KEY), 8 * (NW - KEY - OUT)
    lines = [f"= cpk : SIZE {head + rest} NUMEQUALVERIFY DROP"]
    if slot:
        assert len(slot[0]) == KEY and slot[1] % 4 == 0 and 0 < nw <= OUT
        lines += [f"ow = cpk : {4 * nw} LEFT", "= jd ow : SHA256 EQUALVERIFY", f"consts = : 0x{words(slot[0]).hex()}"]
    else:
        lines += [f"consts = cpk : {8 * KEY} LEFT", f"ow = cpk : {8 * KEY} {4 * nw} SUBSTR"]
    lines += [f"repeat {nw}:", f"    w ow = ow : {peel(4)}", "    consts = consts w : CAT 0x00000000 CAT", "drop ow"]
    if nw < OUT:
        z = 8 * (OUT - nw)
        lines.append(f"consts = consts : 1 {8 * z} LSHIFT {z} LEFT CAT")
    return f"cpk:{head + rest}", lines + [f"consts = consts cpk : {head} {rest} SUBSTR CAT"]


def source(lay: Layout, wp, H, real: bool = True, slot: tuple = None) -> tuple:
    """The source of the leaf and what it holds. wp, H: the opening's parameters and hash. real: the verifier;
    otherwise three of its checks compare with given values, to run the script on arbitrary data: the
    constraints' value against the zerocheck's claim, the final polynomial against the last leaves, and the
    opening's final check. slot: (the program's key, its output's length in bytes) makes the script a verifier
    slot's: one more input on top, the SHA-256 of that output (const_lines)."""
    assert slot is None or (real and packs(lay))
    n, at = lay.n, lay.at
    cbits = wp.m - n
    cur, nxt = argument.slots(lay)
    NC, NN = len(cur), len(nxt)
    _, NW = offsets(lay)
    assert at["sb"] == cur[at["zsq"] + (at["sb"] - at["zsq"]) // 4][0] and [e for e, _ in cur[:8]] == list(range(8))
    sb0 = at["zsq"] + (at["sb"] - at["zsq"]) // 4              # the first S-box cell among the opened values

    # ---- record
    tracer, got = Tracer(), {}
    PCON = object()
    def no_perm(F, I, sb): return [PCON] * SBOXES, pout
    def no_rows(rho, x, same, nx): got.update(same=same, nx=nx)
    bind = E(tracer.node("given", "bind", 0))
    bind.node.val = Val("bind", P)
    with tracing(tracer, c_perm_air=no_perm, a_rows_weight=no_rows, c_elem=elem, c_bind_value=lambda lay, cs: bind):
        cs = symbolic_consts(lay)
        rho = [E(T.node("ent", "rhos", 60 * i)) for i in range(n)]
        pub, _ = public(lay, cs).at(rho)
        cells = [E(T.node("wit", "vals", 24 * k)) for k in range(NC)]
        nexts = [E(T.node("wit", "vals", 24 * (NC + k))) for k in range(NN)]
        rows = [argument.expand(g, v, lay.ncols) for g, v in ((cur, cells), (nxt, nexts))]
        pout = [E(T.node("given", "pout", i)) for i in range(8)]
        scalar, wide = constraints(lay, Ext, rows[0], rows[1], pub)
        assert all(v is PCON for _, v in scalar[:SBOXES]) and not any(v is PCON for _, v in scalar[SBOXES:])
        theta, bcur = E(T.node("given", "theta", 0)), E(T.node("given", "bcur", 0))
        pw, shift = argument.powers(lay, theta)
        claim = t_add(bcur, t_mul(shift, argument.batch(pw, nxt, nexts)))
        point = [E(T.node("ent", "pts", 60 * i)) for i in range(n + cbits)]
        argument.weight_at(lay, pw, shift, rho, point)

    # ---- write
    L = kernels(n) + opening_kernels(wp, H)
    main = len(L)
    em = Emit(L)
    rcs = words([c for r in RC_FULL[:HALF_FULL] for c in r] + RC_PART + [c for r in RC_FULL[HALF_FULL:] for c in r])
    cin, made = const_lines(lay, NW, slot)
    L += ["out ok", *made,
          # every constant is a canonical word (const_lines makes them 8 bytes each); the other lists are checked
          # where they are read
          *[f"= consts : SIZE {8 * NW} NUMEQUALVERIFY DROP"] * (not packs(lay)),
          f"= top0 : SIZE {H.digest_bytes} NUMEQUALVERIFY DROP",
          f"= vals : SIZE {24 * (NC + NN)} NUMEQUALVERIFY DROP",
          "cw = consts",
          f"repeat {NW}:",
          "    w, cw = peel8(cw)",
          f"    = w : {(1 << 32) - 1} ADD 64 RSHIFT 0 NUMEQUALVERIFY",
          "drop cw",
          # what binds the constants before the machine's kappa (circuit.bind_value)
          f"sb = 0x{INIT.hex()} consts : {8 * (NW - 9)} LEFT CAT SHA256 SHA256",
          "bind = chal(sb)",
          "drop sb",
          # the transcript and the zerocheck
          f"st = 0x{INIT.hex()} consts : CAT SHA256",
          "st = st top0 : CAT SHA256",
          "ts = st",
          f"repeat {n + 1}:",
          "    st = st : SHA256",
          "lam = chal(st)",
          "claim = : 0",
          "rhos = : 0",
          "for msg in msgs:",
          "    claim, st, ts, rhos = round(claim, st, ts, rhos, msg)",
          "drop ts"]
    # the permutation's constraints, into the list of scalar constraints (the last one first)
    ins = [em.val(cells[i].node).name for i in range(8)]
    s8 = ", ".join(f"s{i}" for i in range(8))
    full = [f"repeat {HALF_FULL}:", "    repeat 8:", "        c, rcs, sbc, cons = sbox(s0, rcs, sbc, cons)",
            f"        {s8} = {', '.join(f's{i}' for i in range(1, 8))}, c", f"    {s8} = ext8({s8})"]
    L += [f"{s8} = ext8({', '.join(ins)})",
          f"rcs = : 0x{rcs.hex()}",
          f"sbc = vals : {24 * sb0} {24 * SBOXES} SUBSTR",
          "cons = : 0",
          *full,
          f"repeat {PARTIAL}:", "    c, rcs, sbc, cons = sbox(s0, rcs, sbc, cons)",
          f"    {s8} = int8(c, {', '.join(f's{i}' for i in range(1, 8))})",
          *full,
          "drop rcs", "drop sbc"]
    for i in range(8):
        pout[i].node.val = Val(f"s{i}", STATE)
    T_lam = Val("lam", P)
    # the public columns (all of them first: the script comes out 1.5% smaller), then the other constraints
    for x in pub.values():
        if isinstance(x, E):
            em.val(x.node)
    def stored(v) -> str:
        return em.fit(em.val(v.node), ENTRY).name if isinstance(v, E) else str(pack(v))
    for _, v in scalar[SBOXES:]:
        L.append(f"cons = push({stored(v)}, cons)")
    L += ["cons = push(0, cons)"] * (-len(scalar) % 3)
    L.append("wd = : 0")
    for _, v in wide:
        L.append(f"wd = push({stored(v)}, wd)")
    assert 3 * R3 + 7 * ENTRY <= LIMIT and (R3 + 7 * ENTRY) * T_lam.bound <= pk.EXT_PRODUCT
    L += ["acc = : 0",
          f"repeat {-(-len(scalar) // 3)}:", "    acc, cons = triple(acc, lam, cons)",
          f"repeat {len(wide)}:", "    w, wd = peel60(wd)", "    acc = emul(acc, lam) w : ADD",
          "drop cons", "drop wd",
          "value = canon(acc)",
          "cl = canon(claim)"]
    L += ["= value cl : NUMEQUALVERIFY"] if real else ["= value expvalue : NUMEQUALVERIFY",
                                                      "= cl expclaim : NUMEQUALVERIFY"]
    # the claim for the opening: the opened values by powers of theta
    L += ["st = st vals : CAT SHA256 SHA256", "theta = chal(st)"]
    theta.node.val = Val("theta", P)
    runs, last = [], None
    for e, _ in reversed(cur):
        gap = 1 if last is None else last - e
        if runs and runs[-1][0] == gap:
            runs[-1][1] += 1
        else:
            runs.append([gap, 1])
        last = e
    assert last == 0
    L += [f"cb = vals : {24 * NC} LEFT", "bacc = : 0"]
    for gap, count in runs:
        m = em.fit(em.val(pw[gap].node), R3).name
        L += [f"repeat {count}:", f"    bacc, cb = bstep(bacc, {m}, cb)"]
    L.append("drop cb")
    bcur.node.val = Val("bacc", R3 + (1 << 64))
    for e in nexts:
        L.append(f"rc({em.val(e.node).name})")
    L.append(f"claim = {em.fit(em.val(claim.node), R3).name}")
    ins = opening(L, wp, H, real)
    # the weight at the opening's point, and the final check
    same, nx = (em.fit(em.val(got[k].node), R3).name for k in ("same", "nx"))
    L += [f"same = {same}", f"nx = {nx}", "ra = rhos", f"pt = pts : {60 * n} LEFT",
          f"repeat {n}:", "    a, ra = peel60(ra)", "    b, pt = peel60(pt)", "    same, nx = wstep(same, nx, a, b)",
          "drop ra", "drop pt",
          "tw = same nx ws : ADD ADD",
          "lhs = canon(emul(ff, red(tw)))"]
    L += ["ok = lhs canon(claim) : NUMEQUAL"] if real else ["= lhs explhs : NUMEQUALVERIFY", "= fd expfd : EQUALVERIFY",
                                                           "ok = canon(claim) explast : NUMEQUAL"]
    given = "" if real else "expclaim expvalue explhs explast expfd "
    L.insert(main, f"in {given}{' '.join(ins)} vals:{24 * (NC + NN)} {cin} top0:{H.digest_bytes} msgs[{n}]:{24 * D}"
                    + " jd:32" * bool(slot))
    info = dict(nodes=len(tracer.memo), flat_values=em.k, calls=dict(em.ops), scalar=len(scalar), wide=len(wide))
    return "\n".join(L) + "\n", info


# ------------------------------------------------------------------ the same steps on values
def suite(swap: dict = None):
    """The Sha transcript, absorbing other byte strings in place of some."""
    class Transcript(whir.ShaTranscript):
        def absorb(self, elems): self.absorb_digest(words(elems))
        def absorb_digest(self, d): super().absorb_digest((swap or {}).get(d, d))
    return type("Suite", (), {"Transcript": Transcript})


def reference(lay: Layout, cs: Consts, proof: dict, wp, H, swap: dict = None) -> dict:
    """What argument.verify computes, for a proof that need not be valid: the two sides of the checks that
    source(real=False) compares with given values, and the other checks that fail. swap: byte strings the
    transcript absorbs in place of others, for inputs of a wrong length."""
    claim, value, view = argument.replay(lay, cs, proof, wp, H, suite(swap))
    return dict(claim=claim, value=value, finals=view.finals, last=view.last,
                errors=[e for e in view.errors if e not in ("final polynomial", "final check")])


def witness(lay: Layout, cs: Consts, proof: dict, wp, exp: dict = None, slot: tuple = None) -> dict:
    """The script's inputs by name. exp: the reference's values, for source(real=False). slot: as source's."""
    flat, op, R = whir.flat, proof["opening"], wp.rounds
    def steps(msgs, nonces): return b"".join(words(c0 + c2) + n for (c0, c2), n in zip(msgs, nonces))
    items = dict(vals=words(flat(proof["cells"]) + flat(proof["next"])), top0=op.roots[0],
                 msgs=[words(flat(m)) for m in proof["sumcheck"]], fin=words(flat(op.final_coeffs)),
                 fsc=steps(op.final_sumcheck, [b""] * wp.m_final))
    items["cpk" if packs(lay) else "consts"] = packed(lay, cs, slot)
    for i in range(R):
        items[f"sc{i}"] = steps(op.sumcheck[i], op.fold_nonces[i] if wp.fold_pow else [b""] * wp.ks[i])
        items[f"lv{i}"] = b"".join(words(leaf) for leaf in op.leaves[i])
        if wp.depth(i) > wp.top(i):
            items[f"pa{i}"] = b"".join(d for path in op.paths[i][:-1] for d in path)
        items[f"pm{i}"] = b"".join(op.paths[i][-1])
        if i < R - 1:
            items[f"top{i + 1}"], items[f"ood{i}"] = op.roots[i + 1], words(flat(op.ood[i]))
        if wp.query_pow:
            items[f"qn{i}"] = op.nonces[i]
    if exp:
        items.update(expclaim=num(pack(exp["claim"])), expvalue=num(pack(exp["value"])), explhs=num(pack(exp["last"][0])),
                     explast=num(pack(exp["last"][1])), expfd=b"".join(pack(d).to_bytes(60, "little") for d in exp["finals"]))
    return items
