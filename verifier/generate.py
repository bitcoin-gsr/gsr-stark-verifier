#!/usr/bin/env python3
"""Generate the Tapleaf 0xC2 verifier for a RISC Zero v3.0.6 succinct receipt under the `sha-256-padded-t26` suite
and the FRI parameters in reference.py.

The script is specialized to the recursion circuit (RECURSION:rev1v1, po2 18) and to one statement: the
control ID (code root), the control root it must be a leaf of, the inner control root and the claim digest in the
output globals.
Everything else -- the seal, the control-ID inclusion proof and per-query DEEP quotient hints -- is witness.

All field values are packed: an extension element is four 96-bit lanes of one integer (see packed.py). Row
values are kept in RISC Zero's Montgomery (R-scaled) form; every check is linear in them, so the R factor is
carried through instead of being removed.
"""
import struct

import babybear as bb
import packed as pk
import reference as ref
import witness as wit
from babybear import P
from field import FN_SPREAD, PRODUCT_LIMIT, Field, norm
from script import Asm, Script, V, assemble, sparse_int

FN_SPLIT = 6
FN_COLUMN = {16: 7, 64: 8}
FN_QUERY = 9
FN_TAPS = 10
PO2 = wit.PO2
DOMAIN_PO2 = wit.DOMAIN_PO2
D = ref.DIGEST
TOP = wit.TOP
TRACE_LEVELS = wit.TRACE_LEVELS
FRI_ROUNDS = 3
FRI_DOMAIN_PO2 = wit.FRI_DOMAIN_PO2
FRI_LEVELS = wit.FRI_LEVELS
FINAL_DEGREE = 64
OUT_WORDS = 33
MASK_SHORT = 528
MASK_LONG = 10560
CHECK_COMBO = 5
QUERY_ITEMS = ["accum", "accum_path", "code", "code_path", "data", "data_path", "check", "check_path",
               "hints", "fri0", "fri0_path", "fri1", "fri1_path", "fri2", "fri2_path"]
CLAIM_OUT = 16
SETUP_ITEMS = ["out", "ctrl_index", "ctrl_path", "code_top", "data_top", "accum_top", "check_top", "pow_deep",
               "coeff", "pow_batch", "fri_top0", "pow_fold0", "fri_top1", "pow_fold1", "fri_top2", "pow_fold2",
               "final", "pow_query"]
# The kinds of check the verifier makes; each check ends in one VERIFY (see Gen.verify).
CHECKS = ("size", "range", "po2", "outputs", "code root", "control path", "constraint", "z4", "pow", "merkle",
          "deep", "final")
# Per proof of work, the instructions that keep only the transcript pool's bits that must be zero.
POW_LOW_BITS = {kind: [(1 << bits) - 1, "AND"] for kind, bits in ref.POW_BITS.items()}


def word_mask(n_words: int, sel) -> int:
    return sum(0xFFFFFFFF << (32 * i) for i in range(n_words) if sel(i))


class Statement:
    """What the verifier is specialized to (compile-time constants): the control ID (code root), the control root
    it must be a leaf of, the inner control root and the claim digest in the output globals."""

    def __init__(self, receipt: dict) -> None:
        self.control_id = ref.digest(bytes.fromhex(receipt["control_id"]))
        self.control_root = ref.digest(bytes.fromhex(receipt["control_root"]))
        self.inner_control_root = bytes.fromhex(receipt["inner_control_root"])
        self.claim_digest = bytes.fromhex(receipt["claim_digest"])
        if receipt["hashfn"] != ref.HASHFN or receipt["circuit_info"] != "RECURSION:rev1v1":
            raise ValueError("unsupported receipt parameters")

    def fixed_out(self) -> dict[int, int]:
        """Output global index -> required true value (inner control root words, claim digest halves)."""
        fixed = {}
        for i, w in enumerate(struct.unpack("<8I", self.inner_control_root)):
            fixed[2 * i] = w
        for i, h in enumerate(struct.unpack("<16H", self.claim_digest)):
            fixed[CLAIM_OUT + i] = h
        return fixed


class Rng:
    """The padded SHA-256 transcript: pool0/pool1 digests on the stack."""

    def __init__(self, a: Asm, pool0: bytes, pool1: bytes) -> None:
        self.a = a
        self.p0 = a.push(pool0, V("pool0"))
        self.p1 = a.push(pool1, V("pool1"))
        self.used = 0

    def step(self) -> None:
        a = self.a
        a.roll(self.p0)
        a.pick(self.p1)
        p0 = a.op("CAT", 2, V()).op("SHA256", 1, V("pool0")).top()
        a.pick(p0)
        a.roll(self.p1)
        self.p1 = a.op("CAT", 2, V()).op("SHA256", 1, V("pool1")).top()
        self.p0, self.used = p0, 0

    def mix(self, digest: V) -> None:
        """pool0 ^= `digest` zero-padded to 32 bytes, then step. XOR keeps its longer operand's size."""
        a = self.a
        a.roll(digest)
        a.roll(self.p0)
        self.p0 = a.op("XOR", 2, V("pool0")).top()
        self.step()

    def word(self) -> V:
        if self.used == 8:
            self.step()
        a = self.a
        a.pick(self.p0)
        self.used += 1
        return a.substr(4 * self.used - 4, 4, V("w", 1 << 32)).top()

    def elem(self) -> V:
        a = self.a
        acc = self.word()
        for _ in range(5):
            w = self.word()
            a.roll(acc)
            a.push(32)
            a.op("LSHIFT", 2, V())
            a.roll(w)
            acc = a.op("ADD", 2, V()).top()
        a.push(P)
        return a.op("MOD", 2, V("elem", P)).top()

    def ext(self) -> V:
        a = self.a
        es = [self.elem() for _ in range(4)]
        a.roll(es[3])
        for k in (2, 1, 0):
            a.push(pk.W)
            a.op("LSHIFT", 2, V())
            a.roll(es[k])
            a.op("ADD", 2, V())
        return a.relabel(V("ext", P, True))


class Gen:
    def __init__(self, statement: Statement, circuit: dict, disabled: frozenset[str] = frozenset(),
                 record: bool = False) -> None:
        """`disabled`: check labels (see `verify`) whose VERIFY becomes DROP. Tests use this to show which check
        rejects a bad witness; the verifier itself disables nothing. `record` keeps the program of named
        operations (verifier/program.py)."""
        self.record = record
        self.disabled = disabled
        self.labels: set[str] = set()
        self.stmt = statement
        self.circuit = circuit
        self.taps = ref.TapSet(circuit)
        self.layout = wit.Layout(self.taps)
        self.used: dict[int, list | Script] = {}

    def verify(self, label: str, op: str = "") -> list:
        """`op` followed by VERIFY (fused where Script has the opcode) for one check. Its label is a kind from
        CHECKS, followed for repeated kinds by the item, tap combination or FRI round, e.g. "merkle:data"."""
        assert label.split(":")[0] in CHECKS
        self.labels.add(label)
        if label in self.disabled:
            return [op, "DROP"] if op else ["DROP"]
        return [op + "VERIFY"]

    # ---- shared emitters (work on any Asm) ----
    def size_check(self, a: Asm, v: V, n: int) -> None:
        a.roll(v)
        a.raw(assemble(["SIZE", n, *self.verify("size:" + v.tag, "NUMEQUAL")]), 0, reads=1)

    def range_check(self, a: Asm, v: V, masks: dict, n: int, mask_bytes: int) -> None:
        """Every little-endian u32 word of the `n`-byte `v` is < P: add 2^32-P to even (resp. odd) words in
        isolation and require no carry into the neighbouring word. The masks span `mask_bytes`, which must cover
        the item and the carry word above it."""
        assert n + 4 <= mask_bytes, (v.tag, n, mask_bytes)
        a.pick(v)
        a.pick(masks["me"])
        a.op("AND", 2, V())
        a.pick(masks["ce"])
        a.op("ADD", 2, V())
        a.pick(masks["mo"])
        a.op("AND", 2, V())
        a.pick(v)
        a.pick(masks["mo"])
        a.op("AND", 2, V())
        a.pick(masks["co"])
        a.op("ADD", 2, V())
        a.pick(masks["me"])
        a.op("AND", 2, V())
        a.raw(assemble(["OR", 0, *self.verify("range:" + v.tag, "NUMEQUAL")]), 2)

    @staticmethod
    def digest(a: Asm, tag: str = "h") -> V:
        """(data -- its commitment digest): the first D bytes of its SHA-256."""
        return a.op("SHA256", 1, V()).substr(0, D, V(tag)).top()

    @staticmethod
    def top_root(a: Asm, top: V, n: int) -> V:
        level = []
        for i in range(n // 2):
            a.pick(top)
            a.substr(2 * D * i, 2 * D, V())
            level.append(Gen.digest(a))
        while len(level) > 1:
            nxt = []
            for j in range(0, len(level), 2):
                a.roll(level[j])
                a.roll(level[j + 1])
                a.op("CAT", 2, V())
                nxt.append(Gen.digest(a))
            level = nxt
        return level[0]

    def merkle(self, a: Asm, row: V, path: V, levels: int, bits: list[V], top: V, toff: V) -> None:
        a.pick(row)
        self.digest(a, "cur")
        for k in range(levels):
            a.pick(path)
            a.substr(D * k, D, V())
            a.pick(bits[k])
            a.raw(assemble(["IF", "SWAP", "ENDIF", "CAT", "SHA256", D, "LEFT"]), 3, V("cur"))
        a.pick(top)
        a.pick(toff)
        a.push(D)
        a.op("SUBSTR", 3, V())
        a.raw(assemble(self.verify("merkle:" + row.tag, "EQUAL")), 2)

    def column(self, a: Asm, x: V, stride: int, i: int) -> V:
        """Extension element from words (i, i+stride, i+2 stride, i+3 stride) of `x`, packed into 96-bit lanes."""
        a.pick(x)
        a.push(4 * i)
        self.used[FN_COLUMN[stride]] = pk.column_ops(stride)
        return a.call(FN_COLUMN[stride], 2, V("col", P, True)).top()

    # ---- constraint evaluation (poly_ext), one straight-line block in the main script ----
    def poly_ext(self, f: Field, eval_u: list, out_vals: dict, mix: list[V], poly_mix: V) -> V:
        block = self.circuit["poly_ext"]["block"]
        steps = [s for s in block if s[0] not in ("True", "AndEqz", "AndCond")]
        fp: dict = {}  # values of the steps evaluated so far, each right before its first use
        mx: list = []
        pows = {1: poly_mix}

        def powmix(e: int) -> V:
            if e not in pows:
                h = e // 2
                pows[e] = f.mul(powmix(h), powmix(e - h))
            return pows[e]

        def scaled(term, e: int):
            """poly_mix^e * term."""
            return f.mul(powmix(e), term) if e else term

        def add_tot(tot, term):
            if isinstance(tot, int) and tot == 0:
                return term
            return f.add(tot, term)

        def prep(i: int, limit: int) -> None:
            v = fp[i]
            if isinstance(v, V) and v.bound > limit:
                fp[i] = f.reduce(v, consume=False)

        def compute(step):
            op = step[0]
            if op == "Const":
                return norm(step[1])
            if op == "ConstExt":
                return norm(tuple(step[1:5]))
            if op == "Get":
                return eval_u[step[1]]
            if op == "GetGlobal":
                return out_vals[step[2]] if step[1] == 0 else mix[step[2]]
            y, x = value(step[2]), value(step[1])
            cx, cy = not isinstance(x, V), not isinstance(y, V)
            if cx and cy:
                fx, fy = bb_ext(x), bb_ext(y)
                return norm(bb.add(fx, fy) if op == "Add" else bb.sub(fx, fy) if op == "Sub" else bb.mul(fx, fy))
            if op == "Add":
                return y if cx and x == 0 else x if cy and y == 0 else f.add(x, y)
            if op == "Sub":
                return x if cy and y == 0 else f.sub(x, y)
            if (cx and x == 0) or (cy and y == 0):
                return 0
            if cx and x == 1:
                return y
            if cy and y == 1:
                return x
            if isinstance(x, V) and isinstance(y, V):
                limit = pk.EXT_PRODUCT if x.ext and y.ext else PRODUCT_LIMIT
                while fp[step[1]].bound * fp[step[2]].bound >= limit:
                    prep(step[1] if fp[step[1]].bound >= fp[step[2]].bound else step[2], pk.REDUCED)
            return f.mul(fp[step[1]], fp[step[2]])

        def value(i: int):
            if i not in fp:
                fp[i] = compute(steps[i])
            return fp[i]

        for step in block:
            op = step[0]
            if op == "True":
                mx.append((0, 0))
            elif op == "AndEqz":
                tot, e = mx[step[1]]
                term = value(step[2])
                if not (isinstance(term, int) and term == 0):
                    tot = add_tot(tot, scaled(term, e))
                mx.append((tot, e + 1))
            elif op == "AndCond":
                tot, e = mx[step[1]]
                itot, ie = mx[step[3]]
                cond = value(step[2])
                if not (isinstance(itot, int) and itot == 0) and not (isinstance(cond, int) and cond == 0):
                    t = itot if (isinstance(cond, int) and cond == 1) else f.mul(cond, itot)
                    tot = add_tot(tot, scaled(t, e))
                mx.append((tot, e + ie))
        tot = mx[self.circuit["poly_ext"]["ret"]][0]
        assert isinstance(tot, V)
        return tot

    # ---- the per-query function body ----
    def query_body(self, persist: list[V], pv: dict) -> Script:
        items = {n: V(n) for n in QUERY_ITEMS}
        pos = V("pos", 1 << DOMAIN_PO2)
        init = [items[n] for n in reversed(QUERY_ITEMS)] + persist + [pos]
        a = Asm(init)
        a.used, a.rec = self.used, [] if self.record else None
        f = Field(a, used=self.used)
        taps = self.taps

        # position-derived values
        a.pick(pos)
        bits = []
        for _ in range(TRACE_LEVELS):
            b = V("bit", 2)
            a.raw(assemble(["DUP", 1, "AND", 0, "ADD", "SWAP", "2DIV"]), 1, b, V("p"))
            bits.append(b)
        a.op("DROP", 1)

        def derived(ops: list, tag: str) -> V:
            a.pick(pos)
            a.raw(assemble(ops), 1, V(tag, 1 << DOMAIN_PO2))
            return a.top()

        # byte offsets of the top-layer nodes above the rows
        toff = derived([TRACE_LEVELS, "RSHIFT", D, "MUL"], "toff")
        fri_toff = [derived([FRI_LEVELS[r], "RSHIFT", TOP - 1, "AND", D, "MUL"], f"t{r}") for r in range(FRI_ROUNDS)]
        # 4 * pos's low bit, then 4 * each nibble above it: every domain here has 4k + 1 bits
        nib = [derived([4, "MUL", 4, "AND"], "n0"), derived([2, "MUL", 60, "AND"], "n1")]
        nib += [derived([4 * k - 5, "RSHIFT", 60, "AND"], f"n{k}") for k in range(2, DOMAIN_PO2 // 4 + 1)]
        a.drop(pos)

        def power(base: int, bits: int, tag: str) -> V:
            """base^(pos mod 2^bits): the product of one table entry for each of `nib`'s digits below `bits`."""
            assert bits % 4 == 1
            acc: V | None = None
            for k in range(bits // 4 + 1):
                shift = 4 * k - 3 if k else 0
                table = b"".join(struct.pack("<I", pow(base, v << shift, P)) for v in range(16 if k else 2))
                a.push(table)
                a.pick(nib[k])
                a.push(4)
                a.op("SUBSTR", 3, V("t", P))
                if acc is not None:
                    a.raw(assemble(["MUL", P, "MOD"]), 2, V(tag, P))
                acc = a.top()
            assert acc is not None
            return acc

        x = power(bb.ROU_FWD[DOMAIN_PO2], DOMAIN_PO2, "x")
        s_r = [power(bb.ROU_REV[FRI_DOMAIN_PO2[r] + 4], FRI_DOMAIN_PO2[r], f"s{r}") for r in range(FRI_ROUNDS)]
        xf = power(bb.ROU_FWD[FRI_DOMAIN_PO2[-1]], FRI_DOMAIN_PO2[-1], "xf")
        # pos's top nibbles are also the byte offset in a lane of the element each FRI row is queried at
        quot = nib[:-FRI_ROUNDS - 1:-1]
        for v in nib[:-FRI_ROUNDS]:
            a.drop(v)

        # trace and check rows
        rows = {}
        for g in ("accum", "code", "data", "check"):
            row = a.roll(items[g])
            self.size_check(a, row, 4 * self.layout.rows[g])
            self.range_check(a, row, pv["masks"], 4 * self.layout.rows[g], MASK_SHORT)
            path = a.roll(items[g + "_path"])
            self.size_check(a, path, D * TRACE_LEVELS)
            self.merkle(a, row, path, TRACE_LEVELS, bits, pv[g + "_top"], toff)
            a.drop(path)
            rows[g] = row
        groups = {ref.GROUP_ACCUM: "accum", ref.GROUP_CODE: "code", ref.GROUP_DATA: "data"}

        # tot_c = sum over registers of mix^r * row value
        members: list[list[tuple[int, str, int]]] = [[] for _ in range(CHECK_COMBO + 1)]
        for r, reg in enumerate(taps.regs):
            members[reg["combo"]].append((r, groups[reg["group"]], reg["offset"]))
        for i in range(ref.CHECK_SIZE):
            members[CHECK_COMBO].append((taps.reg_count + i, "check", i))
        tot = []
        for c in range(CHECK_COMBO + 1):
            terms = []
            for r, g, off in members[c]:
                a.pick(rows[g])
                a.substr(4 * off, 4, V("w", P))
                if r:
                    a.pick(pv["mixpow"][r])
                    a.op("MUL", 2, V("mw", pk.REDUCED * P, True))
                terms.append(a.top())
            tot.append(f.reduce(f.sum(terms)))
        for g in rows:
            a.drop(rows[g])

        xp = [1, x]
        for _ in range(6):
            xp.append(f.reduce(f.mul(xp[-1], x)))

        hints = a.roll(items["hints"])
        self.size_check(a, hints, 16 * (CHECK_COMBO + 1))
        self.range_check(a, hints, pv["masks"], 16 * (CHECK_COMBO + 1), MASK_SHORT)
        qv = []
        for c in range(CHECK_COMBO + 1):
            a.pick(hints)
            a.push(16 * c)
            qv.append(f.fn(FN_SPREAD, pk.spread_ops(), 2, V("q", 1 << 32, True)))
        a.drop(hints)

        # q_c * D_c(x) == tot_c - U_c(x)
        for c in range(CHECK_COMBO + 1):
            dco = pv["dcoef"][c]
            n = len(dco)
            terms = [f.fetch(dco[0])]
            for j in range(1, n):
                terms.append(f.mul(dco[j], xp[j]))
            terms.append(f.fetch(xp[n]))
            d = f.reduce(f.sum(terms))
            cu = pv["cu"][c]
            terms = [f.fetch(cu[0])]
            for k in range(1, len(cu)):
                terms.append(f.mul(cu[k], xp[k]))
            u = f.sum(terms)
            e = f.mul(qv[c], d, cy=True)
            e = f.add(e, u, True, True)
            e = f.sub(e, tot[c], True, True)
            f.canon(e)
            a.raw(assemble([0, *self.verify(f"deep:{c}", "NUMEQUAL")]), 1)
        for v in qv:
            a.roll(v)
        goal = f.reduce(f.sum(qv))

        # FRI rounds. The witness row lacks the queried element, which must equal the goal: the goal's four
        # words go back in at that element's place in each lane, and the Merkle check is on the row so rebuilt.
        for r in range(FRI_ROUNDS):
            rest = a.roll(items[f"fri{r}"])
            self.size_check(a, rest, 240)
            self.range_check(a, rest, pv["masks"], 240, MASK_SHORT)
            f.canon(goal)
            a.raw(sparse_int(1 << 320), 0, V())
            gw = a.op("ADD", 2, V("goalwords")).top()  # lane j's word at byte 12 * j, whatever the top lane holds
            a.pick(rest)
            a.pick(quot[r])
            a.push(240)
            tail = a.op("SUBSTR", 3, V("tail")).top()  # SUBSTR stops at the end of the string
            a.roll(rest)
            a.pick(quot[r])
            a.op("LEFT", 2, V())
            for j in range(4):
                a.pick(gw)
                a.substr(12 * j, 4)
                a.op("CAT", 2, V())
                a.pick(tail)
                a.substr(60 * j, 60)
                a.op("CAT", 2, V())
            row = a.relabel(V(f"fri{r}"))
            path = a.roll(items[f"fri{r}_path"])
            self.size_check(a, path, D * FRI_LEVELS[r])
            self.merkle(a, row, path, FRI_LEVELS[r], bits, pv[f"fri_top{r}"], fri_toff[r])
            a.drop(path)
            cols = [self.column(a, row, 16, i) for i in range(16)]
            y = f.reduce(f.mul(pv["rmix"][r], s_r[r]))
            lvl, ys, w = cols, y, bb.ROU_REV[4]
            while len(lvl) > 1:
                n = len(lvl) // 2
                nxt = []
                for i in range(n):
                    e = f.add(lvl[i], lvl[i + n])
                    o = f.sub(lvl[i], lvl[i + n], True, True)
                    if i:
                        o = f.mul(o, pow(w, i, P), True)
                    t = f.mul(ys, o, cy=True)
                    nxt.append(f.add(e, t, True, True))
                lvl = nxt
                if n > 1:
                    ys = f.mul(ys, ys)
                w = w * w % P
            goal = f.reduce(f.mul(lvl[0], pow(16, P - 2, P), True))
            a.drop(row)

        # final polynomial at xf, by Horner's rule in xf^16 on blocks of 16 coefficients
        xfp = [1, xf]
        for _ in range(15):
            xfp.append(f.reduce(f.mul(xfp[-1], xf)))
        acc = None
        for j in reversed(range(0, FINAL_DEGREE, 16)):
            terms = [f.mul(f.reduce(acc), xfp[16], True)] if acc else []
            terms += [f.fetch(pv["final"][j])]
            for i in range(1, 16):
                terms.append(f.mul(pv["final"][j + i], xfp[i]))
            acc = f.sum(terms)
        fx = f.canon(acc)
        f.canon(goal)
        a.roll(fx)
        a.raw(assemble(self.verify("final", "NUMEQUAL")), 2)

        for name in QUERY_ITEMS:
            assert not a.has(items[name]), name
        above = len(a.st) - len(persist)
        assert a.st[:len(persist)] == persist
        a.drop_n(above)
        self.body_program = (a.rec, init)
        return a.s

    # ---- setup: transcript, commitments, constraint check, per-proof constants ----
    def generate(self, plan: dict[int, int] | None = None) -> tuple[Script, dict[int, int]]:
        """Emit the verifier; -> (script, read counts). With a first call's counts as `plan`, last reads are rolls."""
        taps, circuit = self.taps, self.circuit
        V.serial = 0
        self.used = {}
        q_items = [[V(f"q{q}.{n}") for n in QUERY_ITEMS] for q in range(ref.QUERIES)]
        s_items = {n: V(n) for n in SETUP_ITEMS}
        base = [v for q in reversed(range(ref.QUERIES)) for v in reversed(q_items[q])]
        m = Asm(base + [s_items[n] for n in reversed(SETUP_ITEMS)], plan)
        m.used, m.rec, m.bodies = self.used, [] if self.record else None, {FN_QUERY}
        f = Field(m, used=self.used)

        # range-check masks
        masks = {}
        for name, pattern in (("me", b"\xff" * 4 + bytes(4)), ("mo", bytes(4) + b"\xff" * 4),
                              ("ce", struct.pack("<I", (1 << 32) - P) + bytes(4)),
                              ("co", bytes(4) + struct.pack("<I", (1 << 32) - P))):
            m.push(pattern)
            size = len(pattern)
            while size < MASK_LONG:
                m.raw(assemble(["DUP", "CAT"]), 1, V())
                size *= 2
            m.push(MASK_LONG)
            masks[name] = m.op("LEFT", 2, V(name + "L")).top()
        short = {}
        for name in masks:
            m.pick(masks[name])
            m.push(MASK_SHORT)
            short[name] = m.op("LEFT", 2, V(name)).top()

        rng_host = ref.Rng()
        for info in (ref.PROOF_SYSTEM_INFO, circuit["circuit_info"].encode()):
            h = ref.h(ref.words_bytes([bb.to_mont(b) for b in info] + [0] * (16 - len(info))))
            rng_host.mix(h)
        rng = Rng(m, rng_host.pool0, rng_host.pool1)

        def commit_bytes(v: V) -> None:
            m.pick(v)
            rng.mix(self.digest(m, "d"))

        def grind(kind: str, r: int | str = "") -> None:
            """Proof of work before a challenge: the nonce mixed into the transcript leaves the low bits of the
            next two words, which are the pool's first eight bytes, zero."""
            nonce = m.roll(s_items[f"pow_{kind}{r}"])
            self.size_check(m, nonce, 8)
            rng.mix(nonce)
            m.pick(rng.p0)
            m.raw(assemble([*POW_LOW_BITS[kind], 0, *self.verify(f"pow:{kind}{r}", "NUMEQUAL")]), 1)
            rng.used = 2

        # output globals and po2
        out = m.roll(s_items["out"])
        self.size_check(m, out, 4 * OUT_WORDS)
        self.range_check(m, out, short, 4 * OUT_WORDS, MASK_SHORT)
        commit_bytes(out)
        m.pick(out)
        m.substr(4 * (OUT_WORDS - 1), 4, V())
        m.raw(assemble([PO2, *self.verify("po2", "NUMEQUAL")]), 1)
        fixed = self.stmt.fixed_out()
        m.pick(out)
        m.push(word_mask(OUT_WORDS, lambda i: i in fixed))
        m.op("AND", 2, V())
        m.push(sum(bb.to_mont(v) << (32 * i) for i, v in fixed.items()))
        m.raw(assemble(self.verify("outputs", "NUMEQUAL")), 2)
        out_vals: dict[int, int | V] = dict(fixed)
        for i in range(circuit["output_size"]):
            if i not in fixed:
                m.pick(out)
                m.substr(4 * i, 4, V())
                m.push(bb.R_INV)
                out_vals[i] = m.raw(assemble(["MUL", P, "MOD"]), 2, V(f"out{i}", P)).top()
        m.drop(out)

        # trace commitments; the code root must be a leaf of the control root
        tops = {}
        for g in ("code", "data", "accum", "check"):
            t = m.roll(s_items[g + "_top"])
            self.size_check(m, t, D * TOP)
            root = self.top_root(m, t, TOP)
            tops[g] = t
            if g == "code":
                m.pick(root)
                m.push(self.stmt.control_id)
                m.raw(assemble(self.verify("code root", "EQUAL")), 2)
                # The leaf index is one byte (eight levels), so the size check also bounds it.
                idx = m.roll(s_items["ctrl_index"])
                self.size_check(m, idx, 1)
                path = m.roll(s_items["ctrl_path"])
                self.size_check(m, path, D * 8)
                cur = m.pick(root)
                for k in range(8):
                    m.roll(cur)
                    m.pick(path)
                    m.substr(D * k, D, V())
                    m.pick(idx)
                    cur = m.raw(assemble([1, "AND", 0, "ADD", "IF", "SWAP", "ENDIF", "CAT", "SHA256", D, "LEFT"]),
                                3, V("cur")).top()
                    if k < 7:
                        m.roll(idx)
                        idx = m.op("2DIV", 1, V("idx")).top()
                m.drop(path)
                m.drop(idx)
                m.roll(cur)
                m.push(self.stmt.control_root)
                m.raw(assemble(self.verify("control path", "EQUAL")), 2)
            rng.mix(root)
            if g == "data":
                mix = [rng.elem() for _ in range(circuit["mix_size"])]
            elif g == "accum":
                poly_mix = rng.ext()
            elif g == "check":
                grind("deep")
                z = rng.ext()

        coeff = m.roll(s_items["coeff"])
        self.size_check(m, coeff, 4 * self.layout.coeff_words)
        self.range_check(m, coeff, masks, 4 * self.layout.coeff_words, MASK_LONG)
        commit_bytes(coeff)
        n_coeff = self.layout.coeff_words // 4
        raw = []
        for c in range(0, n_coeff, 16):
            k = min(16, n_coeff - c)
            m.pick(coeff)
            chunk = m.substr(16 * c, 16 * k, V("chunk")).top()
            for e in range(k):
                m.pick(chunk)
                m.push(16 * e)
                raw.append(f.fn(FN_SPREAD, pk.spread_ops(), 2, V("coef", P, True)))
            m.drop(chunk)
        m.drop(coeff)

        # eval_u: coefficient j of a register's polynomial is raw_j * R^-1, evaluated at z * back_one^back
        zp: list = [None, z]
        for _ in range(4):
            zp.append(f.mul(zp[-1], z))
        zr = [bb.R_INV] + [f.reduce(f.mul(zp[j], bb.R_INV)) for j in range(1, 6)]
        # A register's taps at once: block k (384 bits) of the constant multiplying coefficient j is
        # back_one^(back_k * j), so the sum of the products holds every tap's value; FN_SPLIT peels them off.
        back_one = bb.ROU_REV[PO2]
        block = pk.W * pk.LANES
        self.used[FN_SPLIT] = ["DUP", pk.EXT_MASK4, "AND", "SWAP", block, "RSHIFT"]
        tap_consts: dict[int, int] = {}  # their macro indexes
        eval_u: list[V] = []
        off = 0
        for reg in taps.regs:
            n, backs = reg["size"], reg["backs"]
            assert len(backs) == n
            coefs = [f.mul(raw[off + j], zr[j]) for j in range(n)]
            off += n
            if n == 1:
                eval_u.append(f.fetch(coefs[0]))
                continue
            for j in range(n):
                f.fetch(coefs[j])
                cw = sum(pow(back_one, b * j, P) << (block * k) for k, b in enumerate(backs))
                f.fn(tap_consts.setdefault(cw, FN_TAPS + len(tap_consts)), sparse_int(cw), 0, V("cw"))
                m.op("MUL", 2, V())
            m.add_n(n, V("packed"))
            bnd = coefs[0].bound + sum(c.bound for c in coefs[1:]) * P
            assert bnd < 1 << pk.W
            for k in range(n - 1):
                lo, hi = V("u", bnd, True), V("packed")
                m.call(FN_SPLIT, 1, lo, hi)
                eval_u.append(lo)
            eval_u.append(m.relabel(V("u", bnd, True)))

        result = self.poly_ext(f, eval_u, out_vals, mix, poly_mix)

        nt = taps.num_taps
        s_k = []
        for k in range(4):
            terms = [f.mul(raw[nt + 4 * k], bb.R_INV)]
            for i, rmi in enumerate([0, 2, 1, 3]):
                if i:
                    terms.append(f.mul(raw[nt + rmi + 4 * k], zr[i]))
            s_k.append(f.sum(terms))
        terms = [f.fetch(s_k[0])]
        for k in range(1, 4):
            terms.append(f.mul(s_k[k], tuple(1 if j == k else 0 for j in range(4))))
        check = f.sum(terms)
        zz = f.reduce(f.mul(z, 3))
        for _ in range(PO2):
            zz = f.mul(zz, zz)
        zz = f.add(zz, P - 1)
        check = f.canon(f.mul(check, zz, True, True))
        f.canon(result)
        m.raw(assemble(self.verify("constraint", "NUMEQUAL")), 2)
        z4 = f.mul(zp[2], zp[2])
        f.canon(z4, consume=False)
        m.raw(assemble([pk.W, "RSHIFT", *self.verify("z4")]), 1)

        # FRI batching constants
        grind("batch")
        fri_mix = rng.ext()
        mixpow = [1, fri_mix]
        for _ in range(taps.reg_count + ref.CHECK_SIZE - 2):
            mixpow.append(f.mul(mixpow[-1], fri_mix))
        cu_terms: list[list[tuple[int, int]]] = [[] for _ in range(taps.tot_combo_backs + 1)]
        off = 0
        for r, reg in enumerate(taps.regs):
            for i in range(reg["size"]):
                cu_terms[taps.combo_begin[reg["combo"]] + i].append((r, off + i))
            off += reg["size"]
        for i in range(ref.CHECK_SIZE):
            cu_terms[taps.tot_combo_backs].append((taps.reg_count + i, off + i))
        cu_flat = []
        for terms_k in cu_terms:
            terms = [f.fetch(raw[ci]) if r == 0 else f.mul(mixpow[r], raw[ci]) for r, ci in terms_k]
            cu_flat.append(f.reduce(f.sum(terms)))
        cu = [cu_flat[taps.combo_begin[c]:taps.combo_begin[c + 1]] for c in range(taps.combos_count)]
        cu.append([cu_flat[taps.tot_combo_backs]])

        dcoef = []
        for c in range(taps.combos_count):
            poly: list = [1]
            for back in taps.combo(c):
                root = f.reduce(f.mul(z, pow(back_one, back, P)))
                nxt: list = []
                for j in range(len(poly) + 1):
                    hi = poly[j - 1] if j >= 1 else None
                    lo = None
                    if j < len(poly):
                        lo = root if (isinstance(poly[j], int) and poly[j] == 1) else f.mul(root, poly[j])
                    if lo is None:
                        nxt.append(hi)
                    elif hi is None:
                        nxt.append(f.reduce(f.sub(0, lo)))
                    else:
                        nxt.append(f.reduce(f.sub(hi, lo)))
                poly = nxt
            dcoef.append(poly[:-1])
        dcoef.append([f.reduce(f.sub(0, z4))])

        rmix = []
        for r in range(FRI_ROUNDS):
            t = m.roll(s_items[f"fri_top{r}"])
            self.size_check(m, t, D * TOP)
            rng.mix(self.top_root(m, t, TOP))
            tops[f"fri_top{r}"] = t
            grind("fold", r)
            rmix.append(rng.ext())
        final = m.roll(s_items["final"])
        self.size_check(m, final, 16 * FINAL_DEGREE)
        self.range_check(m, final, masks, 16 * FINAL_DEGREE, MASK_LONG)
        commit_bytes(final)
        final_c = [self.column(m, final, 64, k) for k in range(FINAL_DEGREE)]
        m.drop(final)

        grind("query")

        # the transcript words the query positions come from, after the proof-of-work words
        first = rng.used
        blob = m.pick(rng.p0)
        for _ in range((first + ref.QUERIES - 1) // 8):
            rng.step()
            m.roll(blob)
            m.pick(rng.p0)
            blob = m.op("CAT", 2, V("posblob")).top()

        # what the queries read
        pv = {"masks": short, "mixpow": mixpow, "cu": cu, "dcoef": dcoef, "rmix": rmix, "final": final_c}
        pv.update({g + "_top": tops[g] for g in ("code", "data", "accum", "check")})
        pv.update({f"fri_top{r}": tops[f"fri_top{r}"] for r in range(FRI_ROUNDS)})
        keep: list = list(short.values())
        keep += [tops[k] for k in ("code", "data", "accum", "check")] + [tops[f"fri_top{r}"] for r in range(3)]
        keep += mixpow[1:] + cu_flat + [v for d in dcoef for v in d] + rmix + final_c + [blob]
        assert all(isinstance(v, V) for v in keep)
        for v in keep:
            m.access(v)  # the queries read it, so no earlier read may consume it
        persist = list(m.st[len(base):])
        m.active = False

        body = self.query_body(persist, pv)
        self.used[FN_QUERY] = body

        for q in range(ref.QUERIES):
            m.pick(blob)
            m.substr(4 * (first + q), 4, V())
            m.push((1 << DOMAIN_PO2) - 1)
            m.raw(assemble(["AND", 0, "ADD"]), 2, V("pos"))
            m.call(FN_QUERY, 1)
            block = q_items[q]
            nb = len(m.st) - len(persist)
            assert all(v in block for v in m.st[nb - len(block):nb])
            del m.st[nb - len(block):nb]
        assert m.st == persist
        m.drop_n(len(persist))
        m.push(1, V("ok"))
        self.program = (m.rec, m.st[0], base + [s_items[n] for n in reversed(SETUP_ITEMS)])

        assert sorted(self.used) == list(range(len(self.used)))
        # Macro declarations must open the script.
        script = Script()
        for fid in sorted(self.used):
            body_ops = self.used[fid]
            script.macro(bytes((body_ops if isinstance(body_ops, Script) else assemble(body_ops)).code))
        return script.extend(m.s), m.accesses


def generate_script(receipt: dict, disabled: frozenset[str] = frozenset()) -> bytes:
    """The verifier for `receipt`'s statement. A first pass records how often each value is read; the second pass
    turns last reads into rolls."""
    gen = Gen(Statement(receipt), ref.load_circuit(), disabled)
    return bytes(gen.generate(gen.generate()[1])[0].code)


def bb_ext(c) -> tuple:
    return c if isinstance(c, tuple) else bb.e(c)


def prover_hints(receipt: dict, seal: bytes) -> list[tuple[int, bytes]]:
    """Per query, its position and DEEP quotient hints, for a seal the reference verifier accepts."""
    return [(pos, wit.deep_hints(quots)) for pos, quots in ref.verify_receipt(receipt, seal)]


def build_witness(gen: Gen, receipt: dict, seal: bytes, hints: list | None = None) -> list[bytes]:
    """Witness stack, bottom first; queries deepest (query 0 just below the setup items). `hints` lets tests
    pair any seal (including a rejected one) with chosen positions and hints."""
    if hints is None:
        hints = prover_hints(receipt, seal)
    split = wit.split_seal(seal, gen.layout)
    proof = receipt["control_inclusion_proof"]
    setup = {n: split[n] for n in SETUP_ITEMS if n in split}
    setup["ctrl_index"] = bytes([proof["index"]])
    setup["ctrl_path"] = b"".join(ref.digest(bytes.fromhex(d)) for d in proof["digests"])
    stack = []
    for q in reversed(range(ref.QUERIES)):
        pos, deep = hints[q]
        items = dict(split["queries"][q], hints=deep)
        for r in range(FRI_ROUNDS):
            items[f"fri{r}"] = wit.fri_row(items[f"fri{r}"], pos, r)
        stack += [items[n] for n in reversed(QUERY_ITEMS)]
    stack += [setup[n] for n in reversed(SETUP_ITEMS)]
    return stack

