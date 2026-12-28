"""The last circuit: the rows and constraints that repeat the big step's verifier (wrapper/big-step/bigstep.py).

One Poseidon2 permutation per row. The trace has three parts:

    machine rows    the run of the verifier's program (wrapper/big-step/vm.py), a row per instruction: its sponge,
                    its accumulator and register, the instruction word taken apart, and a running sum for the
                    lookups below
    text rows       the program's instruction words, four a row, hashed to the digest the verifier knows
    one region per WHIR round, cut into equal blocks of a power-of-two length: one block per query and tree
    (round 0 has three trees: the constants, stage 1 and stage 2), and before them, in every round but the last,
    one for the round's out-of-domain point (it has only the weight term):

        one row                the query's index: a permutation of the round's seed and the query's number
        the next nl rows       the leaf's sponge; the same rows add the leaf's fold to a running sum
        the last d rows        the Merkle path, leaf upward; beside it the query's weight term, ending on the
                               block's last row but one (or, in the last round, the final polynomial at its point)

Blocks are filled from the end, so that a path row or a weight-term row at one position means the same in every
round: the constants of those rows are then shared by all regions.

A row reads only itself, the next row and public columns. A public column is a sum of constants on boxes of
rows (a block range times a position range), so the verifier evaluates it at a point from the constants alone
(Pub.at). Values that distant rows share (the challenges, roots, and partial sums of the big step) are such
constants: the prover supplies them and the machine's rows bind them, all in one cell (`tie` in vm.py). That cell
is a sum by powers of a challenge, kappa, so the constants must be fixed before kappa is: the machine's row before
kappa absorbs a digest of them (bind_value), which the verifier computes itself.

Two lookups run through the machine and text rows as one sum of fractions that must end at zero. A machine row
that reads a cell subtracts 1 / (gam - cell - lam * value), and adds mult / (gam - row - lam * result) for its own
result; it also subtracts 1 / (gam2 - row - lam * word) for its instruction word, which a text row adds for each
of its four words. gam and lam are the results of the machine's last rows, so every row's sponge has absorbed
what the fractions are made of before they are drawn: the value read and the instruction word. That word gives
the cell, the multiplicity and the operation uniquely, because each part is a cell with a checked range. The
last row, which draws gam, is chosen after lam is known: its value is fixed to zero, and its word then has to be
the program's for all but a few lam (wrapper/SECURITY.md, lemma 7).

Nothing here needs a second commitment: the lookups' challenges come from the big step's transcript, not from
this proof's, so one tree holds the trace.
"""
from __future__ import annotations

import random
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from gl import (P, ZERO, ONE, SBOXES, Base, lift, inv, e_add, e_sub, e_mul, e_scale, e_x, e_inv, root, perm_air,
                perm_cells)
from whir import Params, ShaTranscript

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "big-step"))
import vm  # noqa: E402

TREES = 3                                  # round 0 opens the constants, stage 1 and stage 2 at the same indices
X = (0, 1, 0)
DIGITS = (("jrem", 6), ("zrem", 6), ("a2", 6), ("a3", 6), ("a4", 6), ("a5", 6))    # a cell's number, base 6
MULT = (("m0", 4), ("m1", 4))                                                      # a multiplicity, base 4
assert 6 ** len(DIGITS) == vm.CELLS and 4 ** len(MULT) == vm.MAXMULT + 1


SINGLE = ("mu", "weight", "kappa", "lam", "gam")                               # constants that are one element


def clog2(x: int) -> int: return max(x - 1, 0).bit_length()


def col3(v) -> tuple:
    """v0 + X v1 + X^2 v2: three extension elements as one."""
    return e_add(v[0], e_add(e_x(v[1]), e_x(e_x(v[2]))))


def elem(v) -> tuple:
    """A constant given by its three words."""
    return tuple(v)


class Layout:
    def __init__(self, pr: Params, prog: vm.Program, extra_rows: int = 0):
        """pr: the big step's opening; prog: its verifier's program, which names the constants' commitment
        (round 0's first tree). extra_rows: rows the trace must also hold, for sizing."""
        R = pr.rounds
        assert pr.ood == 1 and min(pr.ks) >= 2 and R >= 2 and not (pr.fold_pow or pr.query_pow or pr.multi)
        self.pr, self.prog, self.digest = pr, prog, prog.digest()
        self.vk = tuple(prog.rows[prog.names[f"vk{t}"] - 1].imm for t in range(4))
        self.nV, self.nT = len(prog.rows), len(prog.rows) // 4
        self.nimm = sum(r.op == vm.IMM for r in prog.rows)     # the first rows: a constant, then a row to read it
        assert self.nV % 4 == 0 and all(r.op == (vm.IMM if k % 2 == 0 else vm.KEEP) for k, r in enumerate(prog.rows[:2 * self.nimm]))
        self.npub = sum(name.startswith("pub") for name in prog.exports)
        self.nl = [((1 if i == 0 else 3) << pr.ks[i]) // 4 for i in range(R)]      # leaf rows
        self.d = [pr.depth(i) for i in range(R)]                                   # path rows
        self.nv = [pr.vars_after(i) for i in range(R)]                             # weight-term rows
        self.nf = 1 << pr.m_final                                                  # final coefficients
        assert self.nf < self.d[-1] and pr.log_blowup >= 2
        self.logL = [clog2(1 + nl + d) for nl, d in zip(self.nl, self.d)]
        self.idx = [(1 << logL) - d - nl - 1 for logL, nl, d in zip(self.logL, self.nl, self.d)]
        self.B = max(2, max(-(-(64 - d) // (nl + d)) for nl, d in zip(self.nl, self.d)))   # high index bits per row
        row, self.start, self.blocks = self.nV + self.nT, [], []
        for i in range(R):
            row = -(-row >> self.logL[i]) << self.logL[i]
            self.start.append(row)
            self.blocks.append(1 + TREES * pr.queries[0] if i == 0 else pr.queries[i] + (i < R - 1))
            row += self.blocks[i] << self.logL[i]                  # a non-final round's first block: its
        self.used = row                                            # out-of-domain point
        self.n = clog2(row + extra_rows)
        self.rows = 1 << self.n
        # zsq .. wsum hold an extension element each, in the first three of four columns: the proof opens such
        # a four as one value (argument.slots). In a machine row: the accumulator, the register, and the lookups'
        # sum; in a query's rows: the point's powers, the weight term, gamma's power, the fold's sum, the weights' sum
        self.at, off = {}, 0
        for name, w in (("in", 8), ("b", 1), ("jrem", 1), ("hrem", 1), ("zrem", 1), ("rd", 1), ("setb", 1), ("a2", 1),
                        ("a3", 1), ("a4", 1), ("a5", 1), ("m0", 1), ("m1", 1), ("zsq", 4), ("eq", 4), ("g", 4), ("facc", 4),
                        ("wsum", 4), ("sb", SBOXES), ("hb", self.B)):
            self.at[name], off = off, off + w
        self.ncols = off
        sel = ["chain", "po", "po3", "gk", "gi", "fk", "fz", "idx", "PW", "leaf", "pchain", "hany", "hfull", "tonode",
               "plast", "OM1", "s0", "s0q", "ehs", "es", "erow", "zkeep", "xr", "wcarry", "ecol", "wz", "pin", "pinc", "ctr",
               "hchk", "vm", "imm", "tx", "te", "ROW"]
        self.wide = ["FV", "GD", "GI", "Z0", "PT", "FQ", "WV", "WH", "ML1", "ML2", "ML3", "PINL", "POL", "TEX"]
        self.consts = ["GAM", "LAM", "GAM2"]                       # the same on every row
        self.public = sel + ["PIN3", "PO3"] + [f"HM{b}" for b in range(1, self.B)] + self.wide + self.consts

    def parts(self, i: int) -> list:
        """Round i's query blocks by tree: (first block, end), counted within the region."""
        q0, Q = int(i < self.pr.rounds - 1), self.pr.queries[i]
        return [(q0 + t * Q, q0 + (t + 1) * Q) for t in range(TREES if i == 0 else 1)]

    def where(self, row: int) -> str:
        if row < self.nV:
            return f"machine row {row}"
        if row < self.nV + self.nT:
            return f"text row {row - self.nV}"
        for i in reversed(range(self.pr.rounds)):
            if self.start[i] <= row < self.start[i] + (self.blocks[i] << self.logL[i]):
                blk, pos = divmod(row - self.start[i], 1 << self.logL[i])
                return f"round {i}, block {blk}, position {pos}"
        return f"unused row {row}"


@dataclass
class Consts:
    """The public constants: the statement (the public values) and what the big step's verifier derives or
    receives. roots: of stage 1, stage 2 and the later rounds' commitments."""
    publics: list
    roots: list
    seeds: list
    z0s: list
    gammas: list
    point: list
    final: list
    mu: tuple
    sums: list
    weight: tuple
    kappa: tuple
    lam: tuple
    gam: tuple

    @staticmethod
    def fields(lay: Layout) -> list:
        """(name, count, words each), in the order the constants are listed for the verifier."""
        pr, R = lay.pr, lay.pr.rounds
        return [("publics", lay.npub, 1), ("roots", R + 1, 4), ("seeds", R, 3), ("z0s", R - 1, 3), ("gammas", R - 1, 3),
                ("point", pr.m, 3), ("final", 1 << pr.m_final, 3), ("mu", 1, 3), ("sums", R - 1, 3), ("weight", 1, 3),
                ("kappa", 1, 3), ("lam", 1, 3), ("gam", 1, 3)]

    @staticmethod
    def of(lay: Layout, mc: vm.Machine, pf, queries, last: bool = True) -> "Consts":
        """From the big step's proof, the machine's run on it and its queries' results (bigstep.verify).
        last=False: before the machine has drawn kappa, lam and gam, which are left zero."""
        pr, R = lay.pr, lay.pr.rounds
        def get(kind, count): return [mc.get(kind.format(i)) for i in range(count)]
        return Consts(list(mc.publics), list(pf.roots) + list(pf.opening.roots[1:]), get("seed{}", R), get("z0_{}", R - 1),
                      get("gamma{}", R - 1), get("p{}", pr.m), list(pf.opening.final_coeffs), mc.get("mu"),
                      list(queries.sums), queries.weight, *[mc.get(k) if last else ZERO for k in ("kappa", "lam", "gam")])

    @staticmethod
    def unflat(lay: Layout, words: list) -> "Consts":
        """From the constants as words (flat)."""
        it, out = iter(words), {}
        for name, count, width in Consts.fields(lay):
            vals = [next(it) if width == 1 else tuple(next(it) for _ in range(width)) for _ in range(count)]
            out[name] = vals[0] if name in SINGLE else vals
        return Consts(**out)

    @staticmethod
    def dummy(lay: Layout) -> "Consts":
        """Arbitrary values, to count the verifier's work and to run its script without a proof."""
        rng = random.Random(1)
        return Consts.unflat(lay, [rng.randrange(1, P) for _, count, width in Consts.fields(lay) for _ in range(count * width)])

    def well_formed(self, lay: Layout) -> bool:
        try:
            words = self.flat(lay)
            return all(isinstance(x, int) and 0 <= x < P for x in words) and Consts.unflat(lay, words) == self
        except (TypeError, StopIteration):
            return False

    def flat(self, lay: Layout) -> list:
        """The constants as words."""
        out = []
        for name, _, width in Consts.fields(lay):
            vals = [getattr(self, name)] if name in SINGLE else getattr(self, name)
            out += [x for v in vals for x in ([v] if width == 1 else v)]
        return out

    def size(self, lay: Layout) -> int:
        return 8 * len(self.flat(lay))

    def exported(self, lay: Layout) -> list:
        """The values the program folds into its cell `tie`, in its order."""
        vals = {"x": X, "mu": self.mu, "weight": self.weight}
        vals.update({f"pub{i}": lift(v) for i, v in enumerate(self.publics)})
        for i, d in enumerate(self.roots):
            vals[f"root{i + 1}a"], vals[f"root{i + 1}b"] = elem(d[0:3]), lift(d[3])
        for kind, vs in (("seed{}", self.seeds), ("z0_{}", self.z0s), ("gamma{}", self.gammas), ("p{}", self.point),
                         ("final{}", self.final), ("sum{}", self.sums)):
            vals.update({kind.format(i): v for i, v in enumerate(vs)})
        return [vals.get(name, ZERO) for name in lay.prog.exports]


def bind_value(lay: Layout, cs: Consts) -> tuple:
    """What the machine absorbs before it draws kappa: a digest of every constant but kappa, lam and gam."""
    tr = ShaTranscript()
    tr.absorb(cs.flat(lay)[:-9])
    return tr.ext()


def binder(lay: Layout, pf):
    """bind_value for bigstep.verify, from its machine's run so far."""
    return lambda mc, queries: bind_value(lay, Consts.of(lay, mc, pf, queries, last=False))


def tie_value(lay: Layout, cs: Consts) -> tuple:
    """What the machine's cell `tie` must hold: the exported values by powers of kappa."""
    acc = ZERO
    for v in reversed(cs.exported(lay)):
        acc = e_add(e_mul(acc, cs.kappa), v)
    return acc


# ------------------------------------------------------------------ public columns
class Pub:
    """Columns the verifier knows. A term is a constant on a box: the rows blk * 2^logL + pos with blk in
    [b0, b1) and pos in [p0, p1). The constant is a base-field element, or an extension element in the columns
    of lay.wide. ROW has no terms: it is the row's number."""

    def __init__(self, lay: Layout):
        self.n = lay.n
        self.wide, self.terms = set(lay.wide), {name: [] for name in lay.public if name != "ROW" and name not in lay.consts}
        self.const = {}                              # the columns that are one constant on every row

    def add(self, name, v, logL, b0, b1, p0, p1):
        v = v if isinstance(v, tuple) else v % P
        assert isinstance(v, tuple) == (name in self.wide)
        if v not in (0, ZERO) and b0 < b1 and p0 < p1:
            self.terms[name].append((v, logL, b0, b1, p0, p1))

    def table(self) -> dict:
        out = {"ROW": list(range(1 << self.n))}
        out.update({name: [v] * (1 << self.n) for name, v in self.const.items()})
        for name, terms in self.terms.items():
            wide = name in self.wide
            col = [ZERO if wide else 0] * (1 << self.n)
            for v, logL, b0, b1, p0, p1 in terms:
                for blk in range(b0, b1):
                    for pos in range(p0, p1):
                        r = (blk << logL) + pos
                        col[r] = e_add(col[r], v) if wide else (col[r] + v) % P
            out[name] = col
        return out

    def merge(self) -> "Pub":
        """Join a column's terms that differ only in their block ranges, where those are adjacent."""
        for name, terms in self.terms.items():
            out = []
            for t in sorted(terms, key=lambda t: (t[0], t[1], t[4], t[5], t[2])):
                if out and out[-1][:2] + out[-1][4:] == t[:2] + t[4:] and out[-1][3] == t[2]:
                    out[-1] = out[-1][:3] + t[3:]
                else:
                    out.append(t)
            self.terms[name] = out
        return self

    def at(self, point: list) -> tuple:
        """Every column's multilinear extension at the point (point[0]: the lowest row bit), from the terms
        alone, and the extension-field multiplications that took, by kind; "scale": products with a base-field
        constant."""
        n, cnt, cache = self.n, Counter(), {}

        def mul(a, b, kind):
            cnt[kind] += not {a, b} & {ZERO, ONE}                # a product with zero or one is none
            return e_mul(a, b)

        def grow(t, p):
            """eq over one more bit, at one product an entry."""
            up = [mul(x, p, "tables") for x in t]
            return [e_sub(x, y) for x, y in zip(t, up)] + up

        def prefix(t):
            acc = [ZERO]
            for x in t:
                acc.append(e_add(acc[-1], x))
            return acc

        def table(hi):
            """eq(x, point[:hi]) for every x below 2^hi."""
            if ("table", hi) not in cache:
                cache["table", hi] = grow(table(hi - 1), point[hi - 1]) if hi else [ONE]
            return cache["table", hi]

        def sums(hi):
            """Prefix sums of table(hi): a range of positions is then a difference, without products."""
            if ("sums", hi) not in cache:
                cache["sums", hi] = prefix(table(hi))
            return cache["sums", hi]

        def state(lo, hi, b, top):
            """Over the x below a bound whose bits from b up are `top`, the bits below b not yet looked at:
            (the sum of eq(x, point[lo:hi]), the product of the factors of the bound's own bits). Bounds that
            share their high bits share this, and its one product also serves the bound next to it."""
            key = (lo, hi, b, top)
            if key not in cache:
                if b == hi - lo:
                    cache[key] = (ZERO, ONE)
                else:
                    acc, pre = state(lo, hi, b + 1, top >> 1)
                    half = ("half", lo, hi, b, top >> 1)
                    if half not in cache:
                        cache[half] = mul(pre, e_sub(ONE, point[lo + b]), "ranges")
                    term = cache[half]
                    cache[key] = (e_add(acc, term), e_sub(pre, term)) if top & 1 else (acc, term)
            return cache[key]

        def span(lo, hi, a, b):
            """The sum of eq(x, point[lo:hi]) over the x in [a, b)."""
            if lo == 0 and hi <= 8:
                return table(hi)[a] if b == a + 1 else e_sub(sums(hi)[b], sums(hi)[a])
            if b == a + 1:                                       # one x: the product of its bits' factors
                return state(lo, hi, 0, a)[1]
            below = [ONE if x >> (hi - lo) else state(lo, hi, 0, x)[0] for x in (a, b)]
            return e_sub(below[1], below[0])

        def box(*where):
            if where not in cache:
                logL, b0, b1, p0, p1 = where
                cache[where] = mul(span(logL, n, b0, b1), span(0, logL, p0, p1), "boxes")
            return cache[where]

        out = dict(self.const, ROW=ZERO)
        for i, p in enumerate(point):
            out["ROW"] = e_add(out["ROW"], e_scale(1 << i, p))
        for name, terms in self.terms.items():
            shared = Counter(t[1:4] for t in terms)              # terms on the same blocks are added up first
            acc, inner = ZERO, {}
            for v, logL, b0, b1, p0, p1 in terms:
                alone = shared[logL, b0, b1] == 1
                x = box(logL, b0, b1, p0, p1) if alone else span(0, logL, p0, p1)
                if name in self.wide:
                    x = mul(v, x, "constants")
                else:
                    cnt["scale"] += v not in (1, P - 1)
                    x = e_scale(v, x)
                if alone:
                    acc = e_add(acc, x)
                else:
                    inner[logL, b0, b1] = e_add(inner.get((logL, b0, b1), ZERO), x)
            for (logL, b0, b1), x in inner.items():
                acc = e_add(acc, mul(span(logL, n, b0, b1), x, "boxes"))
            out[name] = acc
        return out, cnt


def fold_weights(pr: Params, point: list, i: int) -> list:
    """The fold of a round-i leaf is linear in its base elements: their coefficients, in the leaf's order. A
    leaf holds its elements' first coordinates, then the second and third, so w[4 c + u] = w[4 c] w[u]."""
    mono, out = [ONE], []
    for a in point[sum(pr.ks[:i]):sum(pr.ks[:i + 1])]:
        mono = mono + [e_mul(x, a) for x in mono]
    for _ in range(3 if i else 1):
        out += mono
        mono = [e_x(w) for w in mono]
    return out


def public(lay: Layout, cs: Consts) -> Pub:
    pr, R, B, prog = lay.pr, lay.pr.rounds, lay.B, lay.prog
    pub = Pub(lay)
    pub.const = {"GAM": cs.gam, "LAM": cs.lam, "GAM2": e_add(cs.gam, e_mul(cs.lam, cs.lam))}
    def rows(name, lo, hi, v=1):
        """Rows outside the rounds' regions, as blocks of the shortest length there."""
        k = min(lay.logL)
        for blk in range(lo >> k, -(-hi >> k)):
            pub.add(name, v, k, blk, blk + 1, max(lo - (blk << k), 0), min(hi - (blk << k), 1 << k))
    def one(name, row, v=1): rows(name, row, row + 1, v)

    # ---- the machine's rows, then the program's text
    nV, T1 = lay.nV, lay.nV + lay.nT
    rows("vm", 0, nV)
    pub.add("vm", -1, 1, 0, lay.nimm, 0, 1)      # but for the rows that are a constant
    pub.add("imm", 1, 1, 0, lay.nimm, 0, 1)
    rows("hany", 0, nV)                          # two of the operation's bits are high-bit cells
    rows("HM1", 0, nV)
    for lo, hi in ((0, nV), (nV, T1)):
        rows("chain", lo, hi - 1)                # each row's capacity is the previous output's
        one("pinc", lo)                          # a sponge starts from zero
    for name, v in (("kappa", cs.kappa), ("lam", cs.lam), ("gam", cs.gam)):
        one("po", prog.names[name])
        one("POL", prog.names[name], v)
    one("pin", prog.names["bind"])               # the constants are fixed before kappa
    one("PINL", prog.names["bind"], bind_value(lay, cs))
    one("pin", prog.names["gam"])                # absorbs zero whatever its word says: it is chosen after lam
    one("ehs", 0)                                # the register starts at zero: no row absorbs it
    one("te", prog.names["tie"])
    one("TEX", prog.names["tie"], tie_value(lay, cs))
    rows("tx", nV, T1)
    one("po", T1 - 1)
    one("POL", T1 - 1, lay.digest[0:3])
    one("po3", T1 - 1)
    one("PO3", T1 - 1, lay.digest[3])
    one("wz", 0)                                 # the lookups' sum starts at zero and ends there
    one("wz", T1)

    # ---- one region per round
    for i in range(R):
        logL, final = lay.logL[i], i == R - 1
        L, nl, d, nv, idx = 1 << logL, lay.nl[i], lay.d[i], lay.nv[i], lay.idx[i]
        s = lay.start[i] >> logL                  # the region's blocks: [s, e); the queries': [q0, e)
        e, q0, p0, x0 = s + lay.blocks[i], s + (not final), L - d, L - 2 - nv
        parts = [(s + a, s + b) for a, b in lay.parts(i)]
        w1 = parts[0][1]                          # the weight's terms: the blocks [s, w1) of the first tree
        def per(name, lo, hi, v=1, b0=q0, b1=e): pub.add(name, v, logL, b0, b1, lo, hi)
        per("pin", idx, idx + 1)                  # the index permutation's input: the seed, the query's number
        per("pinc", idx, idx + 1)                 # from 1, and zeros
        per("PINL", idx, idx + 1, cs.seeds[i])
        per("ctr", idx, idx + 1, inv(L))          # ctr * ROW is the block's number plus idx / L
        for a, b in parts:
            per("PIN3", idx, idx + 1, 1 - a - idx * inv(L), b0=a, b1=b)
        per("idx", idx, idx + 1)
        per("PW", idx, idx + 1, 1 << d)
        nh = -(-(64 - d) // B)                    # the index's high bits: B a row, 64 - d in all
        per("hany", idx + 1, idx + nh + 1)
        per("hfull", idx + 1, idx + nh)
        for b in range(1, B):                     # the rows where bit b may be set; for bit 0 that is hany
            per(f"HM{b}", idx + 1, idx + nh + (b < 64 - d - B * (nh - 1)))
        per("pinc", idx + 1, idx + 2)             # leaf rows: idx + 1 .. p0 - 1
        per("chain", idx + 1, p0 - 1)
        per("leaf", idx + 1, p0)
        w, scale = fold_weights(pr, cs.point, i), ONE
        for a, b in parts:                        # the weight of a leaf row's input u is WH * ML{u}; a later
            for c in range(nl):                   # tree's leaves count mu times the one before
                per("WH", idx + 1 + c, idx + 2 + c, e_mul(w[4 * c], scale), b0=a, b1=b)
            scale = e_mul(scale, cs.mu)
        for u in range(1, 4):
            per(f"ML{u}", idx + 1, p0, w[u])
        per("tonode", p0 - 1, L - 1)              # path rows: p0 .. L - 1, the last of them plast, the others
        per("pchain", p0, L - 1)                  # pchain
        per("plast", L - 1, L)
        per("po", L - 1, L)
        per("po3", L - 1, L)
        for (a, b), top in zip(parts, [lay.vk, cs.roots[0], cs.roots[1]] if i == 0 else [cs.roots[i + 1]]):
            per("POL", L - 1, L, top[0:3], b0=a, b1=b)
            per("PO3", L - 1, L, top[3], b0=a, b1=b)
        for pos in range(p0, L):                  # the path row for bit t divides by root(d)^(2^t) = root(d - t).
            per("OM1", pos, pos + 1, inv(root(L - pos)) - 1, b0=s)   # Also on the out-of-domain block, so that
            #                                       rounds share the term: there it only forces zrem * b = 0
        per("s0", p0, p0 + 1, b0=s, b1=w1)        # the chain beside the path starts from the query's point
        per("s0q", p0, p0 + 1, b1=w1)
        if final:
            per("ehs", p0, p0 + 1)
            per("zkeep", p0, p0 + lay.nf)
            per("xr", p0, p0 + lay.nf)
            for l in range(lay.nf):
                per("FQ", p0 + l, p0 + l + 1, cs.final[lay.nf - 1 - l])
            per("hchk", p0 + lay.nf, p0 + lay.nf + 1)
        else:                                     # the weight term's rows end at L - 3 in every round
            per("Z0", p0, p0 + 1, cs.z0s[i], b0=s, b1=s + 1)
            per("zkeep", p0, x0, b0=s, b1=w1)
            per("ehs", x0, x0 + 1, b0=s, b1=w1)
            per("es", x0, x0 + 1, b0=s, b1=w1)
            per("erow", x0, L - 2, b0=s, b1=w1)
            per("xr", x0, L - 2, b0=s, b1=w1)
            for pos in range(x0, L - 2):
                per("PT", pos, pos + 1, cs.point[pr.m - (L - 2 - pos)], b0=s, b1=w1)
            per("ecol", L - 2, L - 1, b0=s, b1=w1)
        gamma = ONE if final else cs.gammas[i]    # g: gamma's power, one more a block; each tree starts anew
        per("gi", 0, 1, b0=s, b1=s + 1)
        per("GI", 0, 1, gamma, b0=s, b1=s + 1)
        per("gk", 0, L, b0=s)
        for t, (a, b) in enumerate(parts):
            per("gk", L - 1, L, -1, b0=b - 1, b1=b)
            if t:
                per("gi", 0, 1, b0=a, b1=a + 1)
                per("GI", 0, 1, e_mul(gamma, gamma), b0=a, b1=a + 1)
            if not final:
                per("GD", L - 1, L, e_sub(gamma, ONE), b0=a if t else s, b1=b - 1)
        per("fk", 0, L, b0=s)
        if final:                                 # the fold is per query: it restarts in every block
            per("fk", L - 1, L, -1, b0=s)
            per("fz", 0, 1, b0=s)
        else:
            per("fk", L - 1, L, -1, b0=e - 1, b1=e)
            per("fz", 0, 1, b0=s, b1=s + 1)
            per("fz", L - 1, L, b0=e - 1, b1=e)
            per("FV", L - 1, L, cs.sums[i], b0=e - 1, b1=e)
            per("wcarry", 0, L, b0=s)             # the weight sum runs through all non-final regions
            if i == R - 2:
                per("wcarry", L - 1, L, -1, b0=e - 1, b1=e)
                per("wz", L - 1, L, b0=e - 1, b1=e)
                per("WV", L - 1, L, cs.weight, b0=e - 1, b1=e)
            else:
                rows("wcarry", lay.start[i] + (lay.blocks[i] << logL), lay.start[i + 1])
            if i == 0:
                per("wz", 0, 1, b0=s, b1=s + 1)
    return pub.merge()


# ------------------------------------------------------------------ constraints
class Row(Base):
    """Arithmetic on a row of the trace: base-field cells, three of which make an extension element."""
    tri, ext = staticmethod(tuple), staticmethod(lift)
    @staticmethod
    def const(k): return k % P
    @staticmethod
    def xmul(a, b): return e_mul(a, b)


class Ext:
    """The same at a point, where every value is an extension element."""
    tri = staticmethod(col3)
    @staticmethod
    def ext(a): return a
    @staticmethod
    def const(k): return lift(k)
    @staticmethod
    def add(a, b): return e_add(a, b)
    @staticmethod
    def sub(a, b): return e_sub(a, b)
    @staticmethod
    def mul(a, b): return e_mul(a, b)
    xmul = mul
    @staticmethod
    def addc(a, c): return ((a[0] + c) % P, a[1], a[2])
    @staticmethod
    def mulc(c, a): return e_scale(c % P, a)
    small = mulc
    @classmethod
    def pow7(cls, a):
        a2 = cls.mul(a, a)
        return cls.mul(cls.mul(cls.mul(a2, a2), a2), a)


def digit(F, x, base: int):
    """x (x - 1) .. (x - base + 1)"""
    acc = x
    for k in range(1, base):
        acc = F.mul(acc, F.sub(x, F.const(k)))
    return acc


def constraints(lay: Layout, F, c: list, n: list, p: dict) -> tuple:
    """(scalar, wide): lists of (name, value) for a row c, the next row n and the public columns p at c, every
    value zero on a valid trace. F: Row for a row of the trace, Ext at a point. A scalar value is in F. A wide
    one is an extension element also on a row, where three cells stand for one: it reads such cells, and three
    outputs or inputs of a permutation, only as v0 + X v1 + X^2 v2."""
    add, sub, mul, mulc, xm, ext, at = F.add, F.sub, F.mul, F.mulc, F.xmul, F.ext, lay.at
    scalar, wide = [], []
    def S(name, v): scalar.append((name, v))
    def W(name, v): wide.append((name, v))
    def tri(r, name): return F.tri(r[at[name]:at[name] + 3])
    def sel(name): return ext(p[name])
    def cell(name): return c[at[name]]
    I, NI = c[0:8], n[0:8]
    cons, out = perm_air(F, I, c[at["sb"]:at["sb"] + SBOXES])
    for v in cons:
        S("permutation", v)

    # what the schedule or a public constant fixes of a permutation's input and output
    olo, ohi, ilo = F.tri(out[0:3]), F.tri(out[4:7]), F.tri(I[0:3])
    W("input", e_sub(xm(sel("pin"), ilo), p["PINL"]))
    S("input", sub(mul(p["idx"], I[3]), add(p["PIN3"], mul(p["ctr"], p["ROW"]))))
    W("input", xm(sel("pinc"), F.tri(I[4:7])))
    S("input", mul(p["pinc"], I[7]))
    W("output", e_sub(xm(sel("po"), olo), p["POL"]))
    S("output", sub(mul(p["po3"], out[3]), p["PO3"]))

    # the next input continues this output: the sponge's capacity, or in a Merkle path the digest as the left
    # or the right half
    b, nb = cell("b"), n[at["b"]]
    S("bit", sub(mul(b, b), b))
    right = mul(p["tonode"], nb)
    left = sub(p["tonode"], right)
    nlo, nhi = F.tri(NI[0:3]), F.tri(NI[4:7])
    W("sponge", xm(sel("chain"), e_sub(nhi, ohi)))
    S("sponge", mul(p["chain"], sub(NI[7], out[7])))
    W("left child", xm(ext(left), e_sub(nlo, olo)))
    S("left child", mul(left, sub(NI[3], out[3])))
    W("right child", xm(ext(right), e_sub(nhi, olo)))
    S("right child", mul(right, sub(NI[7], out[3])))

    # the index: the first output of the index row is jrem + 2^d hrem, with jrem below 2^d and hrem below
    # 2^(64-d). Deliberately not exact: the verifier reads the output as a number below p, and an output below
    # 2^32 - 1 has a second such form (itself plus p), whose index is one higher. That happens with probability
    # 2^-32 a query, so a prover's chance grows by a factor of at most 1 + queries * 2^-32
    jrem, njrem, hrem, nhrem = cell("jrem"), n[at["jrem"]], cell("hrem"), n[at["hrem"]]
    path = add(p["pchain"], p["plast"])
    S("index", add(mul(p["idx"], sub(njrem, out[0])), mul(p["PW"], nhrem)))
    S("index bits", sub(add(mul(p["leaf"], sub(njrem, jrem)), mul(path, sub(jrem, b))),
                        mulc(2, mul(p["pchain"], njrem))))
    high = hrem
    for i in range(lay.B):
        hb = c[at["hb"] + i]
        S("high bit", sub(mul(hb, hb), mul(p[f"HM{i}" if i else "hany"], hb)))
        high = sub(high, mulc(1 << i, hb))
    S("high bits", sub(mul(p["hany"], high), mulc(1 << lay.B, mul(p["hfull"], nhrem))))

    # the query's point z = omega^index: dividing out one bit's power a row leaves 1
    zrem, nzrem = cell("zrem"), n[at["zrem"]]
    S("point", sub(add(mul(p["pchain"], nzrem), p["plast"]), mul(zrem, add(path, mul(b, p["OM1"])))))

    # beside the path: zsq keeps z, then squares it while eq multiplies up g * eq(pow(z), point), a factor
    # 1 - t + (2 t - 1) zsq a row for the point's coordinate t (PT); in the last round zsq keeps z and eq is
    # Horner's rule for the final polynomial
    zsq, nzsq, eq, neq, g, ng = tri(c, "zsq"), tri(n, "zsq"), tri(c, "eq"), tri(n, "eq"), tri(c, "g"), tri(n, "g")
    facc, nfacc, wsum, nwsum = tri(c, "facc"), tri(n, "facc"), tri(c, "wsum"), tri(n, "wsum")
    erow, xr, pt = sel("erow"), sel("xr"), p["PT"]
    factor = e_add(e_sub(erow, pt), xm(e_sub(e_add(e_add(pt, pt), xr), e_add(erow, erow)), zsq))
    W("chain start", e_sub(e_sub(xm(sel("s0"), zsq), p["Z0"]), ext(mul(p["s0q"], zrem))))
    W("product start", e_sub(xm(sel("ehs"), eq), xm(sel("es"), g)))
    W("square", e_add(xm(erow, e_sub(nzsq, xm(zsq, zsq))), xm(sel("zkeep"), e_sub(nzsq, zsq))))
    W("product", e_sub(e_sub(xm(xr, neq), xm(eq, factor)), p["FQ"]))
    W("weight sum", e_sub(xm(sel("wcarry"), e_sub(nwsum, wsum)), xm(sel("ecol"), eq)))
    W("sum's value", e_sub(xm(sel("wz"), wsum), p["WV"]))
    W("final polynomial", xm(sel("hchk"), e_sub(eq, facc)))

    # g: the power of gamma of a block. facc: the sum of g * fold(leaf) over a round's queries
    W("power", e_sub(xm(sel("gk"), e_sub(ng, g)), xm(g, p["GD"])))
    W("power start", e_sub(xm(sel("gi"), g), p["GI"]))
    lin = ext(I[0])
    for u in range(1, 4):
        lin = e_add(lin, xm(p[f"ML{u}"], ext(I[u])))
    W("claim", e_sub(xm(sel("fk"), e_sub(nfacc, facc)), xm(g, xm(p["WH"], lin))))
    W("claim total", e_sub(xm(sel("fz"), facc), p["FV"]))

    # ---- a machine row. Its instruction word, in[3], taken apart: every part has a checked range, so the word
    # gives the parts. In these rows zsq is the accumulator, eq the register, wsum the lookups' sum
    rd, setb, hb0, hb1 = cell("rd"), cell("setb"), c[at["hb"]], c[at["hb"] + 1]
    vma = add(p["vm"], p["imm"])
    S("bit", sub(mul(rd, rd), rd))
    S("bit", sub(mul(setb, setb), setb))
    cellno = mult = None
    for name, base in reversed(DIGITS):
        x = cell(name)
        S("digit", mul(vma, digit(F, x, base)) if name in ("jrem", "zrem") else digit(F, x, base))
        cellno = x if cellno is None else add(mulc(base, cellno), x)
    for name, base in reversed(MULT):
        S("digit", digit(F, cell(name), base))
        mult = cell(name) if mult is None else add(mulc(base, mult), cell(name))
    word = add(add(add(b, mulc(2, hb0)), add(mulc(4, hb1), mulc(8, rd))),
               add(mulc(16, setb), add(mulc(32, mult), mulc(32 * (vm.MAXMULT + 1), cellno))))
    S("word", mul(p["vm"], sub(I[3], word)))
    # a constant's row has no multiplicity, reads nothing and names no cell (its word is the constant, so these
    # cells are no part of it); and nothing is absorbed where the machine takes no M: constants, KEEP, SQUEEZE
    S("constant", mul(p["imm"], add(add(mult, rd), cellno)))
    one = F.const(1)
    W("no input", xm(ext(add(p["imm"], mul(p["vm"], mul(sub(one, rd), sub(one, b))))), ilo))
    # the result, which is the next row's accumulator. Not reading: KEEP, INPUT, SQUEEZE by bits 0 and 1.
    # Reading: bit 2 is MUL or FMA (bit 0); else bits 0 and 1 give the signs of acc and M
    acc, reg, res, nreg = zsq, eq, nzsq, neq
    e0, e1, e2, erd = ext(b), ext(hb0), ext(hb1), ext(rd)
    b01 = ext(mul(b, hb0))
    idle = e_add(e_add(xm(e_sub(e_sub(e_add(ONE, b01), e0), e1), acc), xm(e0, ilo)), xm(e1, olo))
    s_acc = e_sub(e_add(e0, e1), e_add(e_add(b01, b01), b01))
    s_m = e_add(e_sub(ONE, e_add(e1, e1)), e_add(b01, b01))
    linear = e_add(xm(s_acc, acc), xm(s_m, ilo))
    product = e_add(xm(acc, e_add(ilo, xm(e0, e_sub(reg, ilo)))), xm(e0, ilo))
    reading = e_add(linear, xm(e2, e_sub(product, linear)))
    value = e_add(idle, xm(erd, e_sub(reading, idle)))
    W("result", e_add(xm(sel("vm"), e_sub(res, value)), xm(sel("imm"), e_sub(res, ext(I[3])))))
    W("register", e_sub(xm(ext(vma), e_sub(nreg, reg)), xm(xm(sel("vm"), ext(setb)), e_sub(res, reg))))
    W("tie", e_sub(xm(sel("te"), res), p["TEX"]))
    # the lookups. No row but a machine row has a multiplicity, and its three denominators are not zero
    gam, lam, row = p["GAM"], p["LAM"], sel("ROW")
    f_res = e_sub(e_sub(gam, row), xm(lam, res))
    f_read = e_sub(e_sub(gam, ext(cellno)), xm(lam, ilo))
    f_word = e_sub(e_sub(p["GAM2"], row), xm(lam, ext(I[3])))
    step, rw = e_sub(nwsum, wsum), xm(f_read, f_word)
    W("lookup", xm(ext(vma), e_add(e_sub(xm(xm(step, f_res), rw), xm(ext(mult), rw)),
                                   xm(f_res, e_add(xm(erd, f_word), f_read)))))
    # a text row adds its four words, numbered from 4 (the row's number among the text rows)
    base = e_sub(p["GAM2"], e_scale(4, e_sub(row, lift(lay.nV))))
    f = [e_sub(e_sub(base, lift(j)), xm(lam, ext(I[j]))) for j in range(4)]
    lo, hi = xm(f[0], f[1]), xm(f[2], f[3])
    W("text", xm(sel("tx"), e_sub(xm(step, xm(lo, hi)), e_add(xm(e_add(f[0], f[1]), hi), xm(e_add(f[2], f[3]), lo)))))
    return scalar, wide


# ------------------------------------------------------------------ witness
def witness(lay: Layout, mc: vm.Machine, pf, cs: Consts) -> tuple:
    """The trace for a big-step proof, valid or not, and the cells written (row, column). mc: the machine after
    its run on the proof (bigstep.verify); cs gives the constants the rows use."""
    pr, R, at, B, prog, o = lay.pr, lay.pr.rounds, lay.at, lay.B, lay.prog, pf.opening
    T = [[0] * lay.ncols for _ in range(lay.rows)]
    used = set()

    def put(row, name, vals):
        vals = [vals] if isinstance(vals, int) else vals
        for t, v in enumerate(vals):
            T[row][at[name] + t] = v % P
            used.add((row, at[name] + t))

    def hashrow(row, inp):
        put(row, "in", inp)
        return perm_cells(inp)[1]

    # ---- the machine's rows, then the text
    gam, lam, gam2 = cs.gam, cs.lam, e_add(cs.gam, e_mul(cs.lam, cs.lam))
    def frac(base, key, value): return e_inv(e_sub(e_sub(base, lift(key)), e_mul(lam, value)))
    total, cap = ZERO, [0] * 4
    for r, row in enumerate(prog.rows):
        cap = hashrow(r, list(mc.m[r]) + [row.word] + cap)[4:]
        if r:                                      # the first row's accumulator is not used, its register zero
            put(r, "zsq", mc.before[r][0])
            put(r, "eq", mc.before[r][1])
        put(r, "wsum", total)
        total = e_sub(total, frac(gam2, r, lift(row.word)))
        if row.op != vm.IMM:
            put(r, "b", row.op & 1)
            put(r, "hb", [row.op >> 1 & 1, row.op >> 2 & 1])
            put(r, "hrem", row.op >> 1 & 3)
            put(r, "rd", row.op >> 3)
            put(r, "setb", int(row.setb))
            src, mult = row.src or 0, row.mult
            for name, base in DIGITS:
                put(r, name, src % base)
                src //= base
            for name, base in MULT:
                put(r, name, mult % base)
                mult //= base
            total = e_add(total, e_scale(row.mult, frac(gam, r, mc.val[r])))
            if row.op in vm.READS:
                total = e_sub(total, frac(gam, row.src, mc.m[r]))
    put(lay.nV, "zsq", mc.acc)
    put(lay.nV, "eq", mc.b)
    words, cap = prog.words(), [0] * 4
    for k in range(lay.nT):
        cap = hashrow(lay.nV + k, words[4 * k:4 * k + 4] + cap)[4:]
        put(lay.nV + k, "wsum", total)
        for j in range(4):
            total = e_add(total, frac(gam2, 4 * k + j, lift(words[4 * k + j])))
    put(lay.nV + lay.nT, "wsum", total)

    # ---- one region per round
    collect = {}                                   # row -> what it adds to the weight sum
    for i in range(R):
        logL, last = lay.logL[i], i == R - 1
        L, nl, d, nv, idx = 1 << logL, lay.nl[i], lay.d[i], lay.nv[i], lay.idx[i]
        p0, x0 = L - d, L - 2 - nv
        w = fold_weights(pr, cs.point, i)
        omega, gamma, facc, parts = root(d), ONE if last else cs.gammas[i], ZERO, lay.parts(i)
        for blk in range(lay.blocks[i]):
            base = lay.start[i] + blk * L
            tree = next((t for t, (a, b) in enumerate(parts) if a <= blk < b), None)     # None: out of domain
            q = None if tree is None else blk - parts[tree][0]
            g = gamma if q is None else e_mul(gamma, gamma) if q == 0 else e_mul(g, gamma)
            if last:
                facc = ZERO
            fval = [facc] * L
            if q is None:
                z = cs.z0s[i]
            else:
                N = hashrow(base + idx, list(cs.seeds[i]) + [q + 1, 0, 0, 0, 0])[0]
                j, hi = N & ((1 << d) - 1), N >> d
                leaf, path = (o.leaves[i][q], o.paths[i][q]) if not tree else (o.more_leaves[q][tree - 1], o.more_paths[q][tree - 1])
                gs, cap = g, [0] * 4
                for _ in range(tree):
                    gs = e_mul(gs, cs.mu)
                for c in range(nl):
                    out = hashrow(base + idx + 1 + c, leaf[4 * c:4 * c + 4] + cap)
                    cap = out[4:]
                    for u in range(4):
                        facc = e_add(facc, e_mul(gs, e_scale(leaf[4 * c + u], w[4 * c + u])))
                    fval[idx + 2 + c:] = [facc] * (L - idx - 2 - c)
                    put(base + idx + 1 + c, "jrem", j)
                for row in range(-(-(64 - d) // B)):
                    put(base + idx + 1 + row, "hrem", hi >> B * row)
                    put(base + idx + 1 + row, "hb", [hi >> (B * row + b) & 1 for b in range(B)])
                cur, zrem = out[:4], pow(omega, j, P)
                z = lift(zrem)
                for t in range(d):
                    bit, sib = j >> t & 1, list(path[t])
                    cur = hashrow(base + p0 + t, sib + cur if bit else cur + sib)[:4]
                    put(base + p0 + t, "b", bit)
                    put(base + p0 + t, "jrem", j >> t)
                    put(base + p0 + t, "zrem", zrem)
                    zrem = zrem * inv(pow(omega, bit << t, P)) % P
            if last:                               # Horner's rule for the final polynomial at z
                acc = ZERO
                for l in range(lay.nf + 1):
                    put(base + p0 + l, "zsq", z)
                    put(base + p0 + l, "eq", acc)
                    if l < lay.nf:
                        acc = e_add(e_mul(acc, z), cs.final[lay.nf - 1 - l])
            elif not tree:                         # z is kept until x0, then g * eq(pow(z), the later challenges)
                acc = g
                for pos in range(p0, L - 1):
                    put(base + pos, "zsq", z)
                    if pos >= x0:
                        put(base + pos, "eq", acc)
                    if x0 <= pos < L - 2:
                        p = cs.point[pr.m - (L - 2 - pos)]
                        zp = e_mul(z, p)
                        acc = e_mul(acc, e_add(e_sub(e_sub(ONE, z), p), e_add(zp, zp)))
                        z = e_mul(z, z)
                collect[base + L - 2] = acc
            for pos in range(L):
                put(base + pos, "g", g)
                put(base + pos, "facc", fval[pos])
    total = ZERO
    for row in range(lay.start[0], lay.start[R - 2] + (lay.blocks[R - 2] << lay.logL[R - 2])):
        put(row, "wsum", total)
        total = e_add(total, collect.get(row, ZERO))
    for row in range(lay.rows):
        T[row][at["sb"]:at["sb"] + SBOXES] = perm_cells(T[row][0:8])[0]
    return T, used


def traced(lay: Layout, air, publics: list, pf, strict: bool = True) -> tuple:
    """(constants, trace, cells written, the big step's errors) for a big-step proof: its verifier's run
    (bigstep.verify, which rejects a proof of the wrong shape, and with strict any invalid one) as a witness."""
    import bigstep
    mc, out = bigstep.verify(air, lay.pr, lay.prog, lay.vk, publics, pf, strict, binder(lay, pf))
    cs = Consts.of(lay, mc, pf, out)
    return (cs, *witness(lay, mc, pf, cs), out.errors)


def failures(lay: Layout, trace: list, table: dict, only=None):
    """Yields every (row, constraint) that fails. only: the rows to check."""
    for r in (range(lay.rows) if only is None else only):
        p = {k: col[r] for k, col in table.items()}
        scalar, wide = constraints(lay, Row, trace[r], trace[(r + 1) % lay.rows], p)
        for name, v in scalar + wide:
            if v not in (0, ZERO):
                yield r, name


def check(lay: Layout, trace: list, table: dict, only=None):
    """The first (row, constraint) that fails, or None."""
    return next(failures(lay, trace, table, only), None)
