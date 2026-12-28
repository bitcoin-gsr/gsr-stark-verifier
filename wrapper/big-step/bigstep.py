"""The big step: a constraint system in ZisK's form, proved with a zerocheck and one WHIR opening over Goldilocks^3.

An AIR here is what zisk/tools/extract.py keeps of ZisK's last stage: 2^n rows; three tables of base-field columns
(constants, stage 1, stage 2, the last made after two challenges); the values its constraint reads, each a column
(or three, as one extension element) at a row offset; and the constraint as straight-line code over those values,
three challenges and the public values. The code must give zero on every row, rows taken cyclically.

The protocol:
  1. commit to stage 1; draw alpha, gamma; commit to stage 2; draw vc and tau;
  2. zerocheck: sum over rows of eq(tau, row) * code(row) = 0, by a sumcheck that ends at a point rho;
  3. send the values at rho, grouped by table and offset; the verifier runs the code on them;
  4. challenges theta (within a group) and vartheta (across groups) fold all values into one claim
     sum_T <table T, weight T>, and a second sumcheck over rows and columns reduces it to the three tables at
     one point r;
  5. one WHIR opening of the three tables at r, as whir.py's, the tables joined by a challenge mu.

Each table is one multilinear polynomial, row bits low and column bits high, committed as whir.py does, with
Poseidon2. The transcript, and all of the verifier's arithmetic on what it absorbs, is the run of one program for
the machine of vm.py (program): the verifier's only other work is the Merkle queries. The constants' commitment
is part of that program.

    python3 -B bigstep.py          # a small constraint system: proved, verified, and invalid proofs rejected
"""
from __future__ import annotations

import copy
import sys
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "last-circuit"))
import vm  # noqa: E402
import whir  # noqa: E402
from gl import P, ZERO, ONE, lift, root, e_add, e_sub, e_mul, e_x  # noqa: E402
from whir import Reject, exts, eq_eval, eq_table, fold, horner, pow_point  # noqa: E402

H = whir.Poseidon
X = (0, 1, 0)


@dataclass(frozen=True)
class Air:
    n: int                 # log2 rows
    widths: tuple          # base columns of the constants, of stage 1 and of stage 2
    evals: tuple           # (table, column, 1 or 3 columns, row offset) of each value the code reads
    code: tuple            # (op, destination, operand, operand); an operand is (kind, id) as in circuit.json
    publics: int
    degree: int            # of the code in the values

    @property
    def c(self): return max(max(self.widths) - 1, 1).bit_length()       # column bits of every table
    @property
    def m(self): return self.n + self.c

    def groups(self) -> list:
        """(table, offset, the values there), in the order the values are sent."""
        by = {}
        for s, (table, _, _, offset) in enumerate(self.evals):
            by.setdefault((table, offset), []).append(s)
        return [(t, o, ids) for (t, o), ids in sorted(by.items())]


def degree(code) -> int:
    deg = {}
    def of(s): return 1 if s[0] == "eval" else deg[s[1]] if s[0] == "tmp" else 0
    for op, dest, a, b in code:
        deg[dest] = of(a) + of(b) if op == "mul" else max(of(a), of(b))
    return deg[code[-1][1]]


def run(code, evals: list, challenges: list, publics: list) -> tuple:
    """The code's last result, over the extension field."""
    tmp = {}
    def get(s):
        kind, i = s
        return evals[i] if kind == "eval" else tmp[i] if kind == "tmp" else challenges[i] if kind == "challenge" \
            else lift(publics[i]) if kind == "public" else lift(i)
    for op, dest, a, b in code:
        tmp[dest] = {"add": e_add, "sub": e_sub, "mul": e_mul}[op](get(a), get(b))
    return tmp[code[-1][1]]


def shift_kernel(rho: list, z: list, offset: int) -> tuple:
    """sum over rows y of eq(rho, y) eq(z, y + offset), rows taken cyclically: the value at rho of a column read
    `offset` rows ahead is the column's inner product with this in z. Adds the offset bit by bit: acc holds the
    sums over the lower bits by carry."""
    offset %= 1 << len(rho)
    acc = [ONE, ZERO]
    for i, (a, b) in enumerate(zip(rho, z)):
        ab = e_mul(a, b)
        up, down = e_sub(b, ab), e_sub(a, ab)               # y = 0 and z = 1; y = 1 and z = 0
        same = e_add(e_sub(e_sub(ONE, a), b), e_add(ab, ab))    # y = z
        if offset >> i & 1:                                 # z = y + 1 + carry
            acc = [e_mul(acc[0], up), e_add(e_mul(acc[0], down), e_mul(acc[1], same))]
        else:                                               # z = y + carry
            acc = [e_add(e_mul(acc[0], same), e_mul(acc[1], up)), e_mul(acc[1], down)]
    return e_add(acc[0], acc[1])


# ------------------------------------------------------------------ the verifier's program
def program(air: Air, wp: whir.Params, vk: tuple) -> vm.Program:
    """The transcript and the verifier's arithmetic. Names: the challenges alpha, gamma, vc, tau{i}, rho{i}, theta,
    vth, r{l}, mu, then the opening's p{l}, z0_{i}, seed{i} (round i's query indices come from it), gamma{i}.
    Given from outside: x (the extension's generator), sum{i} (the queries' part of round i's claim) and weight
    (the query and out-of-domain terms of the weight at the final point), which the caller computes from the
    leaves. constraints, batching and final check name the results that must be zero."""
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 4 * len(air.code) + 1000))
    b, n, m, D, R = vm.Builder(), air.n, air.m, air.degree, wp.rounds
    def chain(cells):
        """sum_i B^i cells[i]"""
        b.load(cells[-1])
        for c in reversed(cells[:-1]):
            b.fma(c)
        return b.cur
    assert wp.m == m and wp.ood == 1 and not (wp.fold_pow or wp.query_pow or wp.multi)
    for t, x in enumerate(vk):
        b.names[f"vk{t}"] = b.imm(x)
    zero, one = b.imm(0), b.imm(1)
    for num in sorted({s[1] % P for op in air.code for s in op[2:] if s[0] == "number"}):
        b.imm(num)
    xcell = b.inp(feed=("given", "x"), name="x")
    pub = [b.inp(feed=("public", i), name=f"pub{i}") for i in range(air.publics)]
    b.inp(name="root1a"), b.inp(name="root1b")
    ch = [b.squeeze(name="alpha"), b.squeeze(name="gamma")]
    b.inp(name="root2a"), b.inp(name="root2b")
    ch.append(b.squeeze(name="vc"))
    tau = [b.squeeze(name=f"tau{i}") for i in range(n)]

    # ---- zerocheck: a message holds the round polynomial's coefficients 1 .. D, without its factor eq(tau, .)
    claim, rho = zero, []
    for i in range(n):
        cf = [b.inp() for _ in range(D)]
        b.load(cf[0])
        for c in cf[1:]:
            b.add(c)
        b.mul(tau[i])
        c0 = b.rsub(claim)
        rho.append(b.squeeze(name=f"rho{i}", setb=True))
        b.load(cf[-1])
        for c in reversed(cf[:-1]):
            b.fma(c)
        claim = b.fma(c0)

    # ---- the values, and the constraint code on them
    groups = air.groups()
    ev = {}
    for _, _, ids in groups:
        for s in ids:
            ev[s] = b.inp()
    defs = {op[1]: op for op in air.code}
    uses = Counter(s[1] for op in air.code for s in op[2:] if s[0] == "tmp")
    tmp = {}
    def cell(s):
        kind, i = s
        return ev[i] if kind == "eval" else tmp[i] if kind == "tmp" else ch[i] if kind == "challenge" \
            else pub[i] if kind == "public" else b.imm(i)
    def emit(t):
        op, dest, x, y = defs[t]
        kids = [s for s in (x, y) if s[0] == "tmp"]
        for s in sorted(kids, key=lambda s: uses[s[1]] == 1):    # a result used once last: it is then at hand
            if s[1] not in tmp:
                emit(s[1])
        tmp[dest] = {"add": b.sum, "mul": b.prod, "sub": b.diff}[op](cell(x), cell(y))
    emit(air.code[-1][1])
    b.names["constraints"] = b.diff(tmp[air.code[-1][1]], claim)

    # ---- the values as one claim: sum_g vth^g sum_i theta^i (group g's value i)
    theta = b.squeeze(name="theta", setb=True)
    vth = b.squeeze(name="vth")
    sums = [chain([ev[s] for s in ids]) for _, _, ids in groups]
    b.load(vth, setb=True)
    claim = chain(sums)
    def step(name):
        """A sumcheck message (c0, c2) and its challenge."""
        nonlocal claim
        c0, c2 = b.inp(), b.inp()
        a = b.squeeze(name=name, setb=True)
        b.load(c2), b.fma(claim), b.sub(c0), b.sub(c0), b.sub(c2)
        claim = b.fma(c0)
        return a
    r = [step(f"r{l}") for l in range(m)]
    claims = [b.inp() for _ in range(3)]

    # ---- the weights at r. Zero and one are known without a row
    def pmul(x, y):
        return None if None in (x, y) else y if x == "1" else x if y == "1" else b.prod(x, y)
    def padd(x, y):
        return y if x is None else x if y is None else b.sum(x, y)
    up, down, same = [], [], []
    for j in range(n):                             # as shift_kernel, for the row bit j
        ab = b.prod(rho[j], r[j])
        up.append(b.diff(r[j], ab))
        down.append(b.diff(rho[j], ab))
        b.sum(ab, ab), b.sub(rho[j]), b.sub(r[j])
        same.append(b.add(one))
    offsets = sorted({o % (1 << n) for _, _, _, o in air.evals})
    k = next(k for k in range(n + 1) if len({o >> k for o in offsets}) <= 2)
    low = {}
    def node(level, value):
        """The two sums of shift_kernel after the low `level` bits of an offset."""
        if level == 0:
            return "1", None
        if (level, value) not in low:
            j = level - 1
            s0, s1 = node(j, value & ((1 << j) - 1))
            low[level, value] = (pmul(s0, up[j]), padd(pmul(s0, down[j]), pmul(s1, same[j]))) if value >> j & 1 \
                else (padd(pmul(s0, same[j]), pmul(s1, up[j])), pmul(s1, down[j]))
        return low[level, value]
    high = {}
    for cls in sorted({o >> k for o in offsets}):  # the bits from k up: what they make of the two sums
        u = v = "1"
        for j in reversed(range(k, n)):
            if cls >> (j - k) & 1:
                u, v = padd(pmul(u, up[j]), pmul(v, down[j])), pmul(v, same[j])
            else:
                u, v = pmul(u, same[j]), padd(pmul(u, up[j]), pmul(v, down[j]))
        high[cls] = u, v
    kernel = {}
    for o in offsets:
        s0, s1 = node(k, o & ((1 << k) - 1))
        u, v = high[o >> k]
        kernel[o] = padd(pmul(u, s0), pmul(v, s1))
    need = {col + d for _, col, dim, _ in air.evals for d in range(dim)}
    sel = {0: "1"}                                 # eq(the column part of r, column)
    for j in range(air.c):
        want, nxt = {col & ((2 << j) - 1) for col in need}, {}
        for i, x in sel.items():
            lo, hi = i, i | 1 << j
            if lo in want or hi in want:
                top = r[n + j] if x == "1" else b.prod(x, r[n + j])
                nxt[hi] = top
                if lo in want:
                    nxt[lo] = b.diff(one if x == "1" else x, top)
        sel = nxt
    def column(s):
        _, col, dim, _ = air.evals[s]
        if dim == 3 and ("x", col) not in sel:
            b.prod(sel[col + 2], xcell), b.add(sel[col + 1]), b.mul(xcell)
            sel["x", col] = b.add(sel[col])
        return sel["x", col] if dim == 3 else sel[col]
    cols = [[column(s) for s in ids] for _, _, ids in groups]
    b.load(theta, setb=True)
    terms = []
    for (t, o, _), cs in zip(groups, cols):
        chain(cs)
        b.mul(kernel[o % (1 << n)])
        terms.append(b.mul(claims[t]))
    b.load(vth, setb=True)
    chain(terms)
    b.sub(claim, name="batching")

    # ---- the opening: whir.open_verify's transcript and arithmetic
    b.squeeze(name="mu", setb=True)
    claim = chain(claims)
    point = []
    for i in range(R):
        point += [step(f"p{len(point) + t}") for t in range(wp.ks[i])]
        if i == R - 1:
            final = [b.inp(name=f"final{c}") for c in range(1 << wp.m_final)]
        else:
            b.inp(name=f"root{i + 3}a"), b.inp(name=f"root{i + 3}b")
            b.squeeze(name=f"z0_{i}")
            y0 = b.inp()
        b.squeeze(name=f"seed{i}")
        if i < R - 1:
            g = b.squeeze(name=f"gamma{i}")
            given = b.inp(feed=("given", f"sum{i}"), name=f"sum{i}")
            b.prod(y0, g), b.add(claim)
            claim = b.add(given)
    point += [step(f"p{len(point) + t}") for t in range(wp.m_final)]
    for a in point[m - wp.m_final:]:               # fold(final, the last challenges)
        final = [b.sum(b.prod(final[2 * t + 1], a), final[2 * t]) for t in range(len(final) // 2)]
    acc = None
    for x, y in zip(r, point):                     # eq(r, point)
        xy = b.prod(x, y)
        b.add(xy), b.sub(x), b.sub(y)
        f = b.add(one)
        acc = f if acc is None else b.prod(f, acc)
    b.sum(b.inp(feed=("given", "weight"), name="weight"), acc)
    b.mul(final[0])
    b.sub(claim, name="final check")

    # ---- what the verifier compares with values of its own, as one cell; then the lookup's challenges. Whoever
    # supplies those values binds them first: kappa must not be known when they are chosen
    b.inp(feed=("given", "bind"), name="bind")
    b.squeeze(name="kappa", setb=True)
    b.names["tie"] = chain([b.names[name] for name in exports(air, wp)])
    b.squeeze(name="lam"), b.squeeze(name="gam")
    return b.finish(exports(air, wp))


ZEROS = ("constraints", "batching", "final check")


def exports(air: Air, wp: whir.Params) -> list:
    """The cells the verifier knows: the public values, what the queries use and compute, and the results that
    must be zero. A digest is two cells."""
    R = wp.rounds
    out = ["x"] + [f"pub{i}" for i in range(air.publics)] + [f"root{i}{h}" for i in range(1, R + 2) for h in "ab"]
    for kind, count in (("seed{}", R), ("z0_{}", R - 1), ("gamma{}", R - 1), ("p{}", wp.m), ("final{}", 1 << wp.m_final)):
        out += [kind.format(i) for i in range(count)]
    return out + ["mu"] + [f"sum{i}" for i in range(R - 1)] + ["weight"] + list(ZEROS)


# ------------------------------------------------------------------ proofs
@dataclass
class Proof:
    roots: list = field(default_factory=list)       # of stage 1 and stage 2
    zerocheck: list = field(default_factory=list)   # per row variable: the round polynomial's coefficients 1 .. degree
    evals: list = field(default_factory=list)
    batching: list = field(default_factory=list)    # per variable: (c0, c2)
    claims: list = field(default_factory=list)      # the three tables at r
    opening: whir.Proof = None

    def size(self) -> int:
        return (32 * 2 + 24 * (sum(map(len, self.zerocheck)) + len(self.evals) + 2 * len(self.batching)
                               + len(self.claims)) + self.opening.size(32) + 32 * 2)


def halves(d) -> list:
    """A digest as two inputs of the machine."""
    return [tuple(d[:3]), (d[3], 0, 0)]


def values(air: Air, table: list) -> list:
    """A table (columns of 2^n integers) as the hypercube values of its polynomial."""
    zero = [0] * (1 << air.n)
    return [x for col in range(1 << air.c) for x in (table[col] if col < len(table) else zero)]


def commit(air: Air, wp: whir.Params, table: list) -> tuple:
    coeffs = whir.coeff_table(values(air, table))
    return coeffs, whir.commit(H, coeffs, wp, 0)


def inputs(air: Air, pf: Proof) -> list:
    """The proof's part of what the machine absorbs, in order."""
    o = pf.opening
    out = halves(pf.roots[0]) + halves(pf.roots[1]) + [c for msg in pf.zerocheck for c in msg]
    out += [pf.evals[s] for _, _, ids in air.groups() for s in ids]
    out += [c for msg in pf.batching for c in msg] + list(pf.claims)
    for i, msgs in enumerate(o.sumcheck):
        out += [c for msg in msgs for c in msg]
        out += list(o.final_coeffs) if i == len(o.sumcheck) - 1 else halves(o.roots[i + 1]) + [o.ood[i][0]]
    return out + [c for msg in o.final_sumcheck for c in msg]


@dataclass
class Queries:
    """What the queries add to the machine's run, and what the last circuit repeats of them."""
    errors: list = field(default_factory=list)
    sums: list = field(default_factory=list)        # per non-final round: sum over the queries of g * y
    weight: tuple = ZERO
    terms: list = field(default_factory=list)       # (g, z, the round's first variable)


def round_queries(wp: whir.Params, mc: vm.Machine, o: whir.Proof, tops: list, i: int, out: Queries, check=True):
    """Round i's queries: the Merkle paths, and the import the machine needs to go on. tops: the three
    commitments."""
    R, start = wp.rounds, sum(wp.ks[:i])
    alphas = [mc.get(f"p{start + t}") for t in range(wp.ks[i])]
    omega, final = root(wp.depth(i)), i == R - 1
    mu = mc.get("mu")
    ys, zs = [], []
    for q in range(wp.queries[i]):
        j = mc.index(f"seed{i}", q, wp.depth(i))
        leaf = o.leaves[i][q]
        if check and not whir.merkle_ok(H, leaf, j, o.paths[i][q], tops[0] if i == 0 else o.roots[i]):
            out.errors.append("merkle")
        vals = [lift(x) for x in leaf] if i == 0 else [tuple(leaf[e::len(leaf) // 3]) for e in range(len(leaf) // 3)]
        y, g = fold(vals, alphas), ONE
        for t in range(2 if i == 0 else 0):
            other = o.more_leaves[q][t]
            if check and not whir.merkle_ok(H, other, j, o.more_paths[q][t], tops[t + 1]):
                out.errors.append("merkle")
            g = e_mul(g, mu)
            y = e_add(y, e_mul(g, fold([lift(x) for x in other], alphas)))
        ys.append(y)
        zs.append(lift(pow(omega, j, P)))
    if final:
        if any(horner(o.final_coeffs, z) != y for y, z in zip(ys, zs)):
            out.errors.append("final polynomial")
        return
    gamma, g, total = mc.get(f"gamma{i}"), ONE, ZERO
    for nth, (y, z) in enumerate(zip([None] + ys, [mc.get(f"z0_{i}")] + zs)):
        g = e_mul(g, gamma)
        if nth:
            total = e_add(total, e_mul(g, y))
        out.terms.append((g, z, start + wp.ks[i]))
    out.sums.append(total)
    mc.given[f"sum{i}"] = total


def finish(wp: whir.Params, mc: vm.Machine, out: Queries, bind=None):
    """bind(mc, out): what the machine absorbs before kappa, for the last circuit (circuit.binder). No check here
    depends on it."""
    point = [mc.get(f"p{l}") for l in range(wp.m)]
    for coef, z, start in out.terms:
        out.weight = e_add(out.weight, e_mul(coef, eq_eval(pow_point(z, wp.m - start), point[start:])))
    mc.given["weight"] = out.weight
    mc.get("final check")
    mc.given["bind"] = bind(mc, out) if bind else ZERO
    assert mc.run()


def prove(air: Air, wp: whir.Params, prog: vm.Program, consts: list, committed: tuple, stage1: list, stage2,
          publics: list, cheat: str = "") -> Proof:
    """In plain Python, for small systems. committed: commit() of the constants; stage2(alpha, gamma): the
    stage-2 columns. cheat: "eval" sends a wrong value, "claim" a wrong table value, "fold" commits to a wrong
    folded oracle, "final" sends a wrong final polynomial."""
    import argument
    N, D, m, R = 1 << air.n, air.degree, air.m, wp.rounds
    mc = vm.Machine(prog, publics)
    mc.given["x"] = X
    polys, tables = [committed, commit(air, wp, stage1)], [consts, stage1]
    mc.put(*halves(polys[1][1].root))
    alpha, gamma = mc.get("alpha"), mc.get("gamma")
    tables.append(stage2(alpha, gamma))
    polys.append(commit(air, wp, tables[2]))
    mc.put(*halves(polys[2][1].root))
    vc = mc.get("vc")
    tau = [mc.get(f"tau{i}") for i in range(air.n)]
    pf = Proof(roots=[polys[1][1].root, polys[2][1].root])

    def column(table, col, dim, offset):
        cols = tables[table][col:col + dim]
        return [tuple(c[(y + offset) % N] for c in cols) + (0,) * (3 - dim) for y in range(N)]
    tabs = [column(*e) for e in air.evals]                     # per value, its column over the rows
    def send(msg):
        pf.zerocheck.append(msg)
        mc.put(*msg)
        return mc.get(f"rho{len(pf.zerocheck) - 1}")
    rho, pf.evals = argument.zerocheck([list(row) for row in zip(*tabs)], tau, D,
                                       lambda v: run(air.code, v, [alpha, gamma, vc], publics), send)
    if cheat == "eval":
        pf.evals[1] = e_add(pf.evals[1], ONE)
    groups = air.groups()
    mc.put(*[pf.evals[s] for _, _, ids in groups for s in ids])
    theta, vth = mc.get("theta"), mc.get("vth")
    eqr, W, outer = eq_table(rho), [[ZERO] * (1 << m) for _ in range(3)], ONE
    for table, offset, ids in groups:
        g = outer
        for s in ids:
            _, col, dim, _ = air.evals[s]
            gx = g
            for d in range(dim):
                base = (col + d) << air.n
                for row in range(N):
                    W[table][base + row] = e_add(W[table][base + row], e_mul(gx, eqr[(row - offset) % N]))
                gx = e_x(gx)
            g = e_mul(g, theta)
        outer = e_mul(outer, vth)
    F = [[lift(x) for x in values(air, t)] for t in tables]
    r = []
    for l in range(m):
        c0 = c2 = ZERO
        for f, w in zip(F, W):
            for f0, f1, w0, w1 in zip(f[0::2], f[1::2], w[0::2], w[1::2]):
                c0, c2 = e_add(c0, e_mul(f0, w0)), e_add(c2, e_mul(e_sub(f1, f0), e_sub(w1, w0)))
        pf.batching.append((c0, c2))
        mc.put(c0, c2)
        r.append(mc.get(f"r{l}"))
        F = [[e_add(x, e_mul(r[-1], e_sub(y, x))) for x, y in zip(f[0::2], f[1::2])] for f in F]
        W = [[e_add(x, e_mul(r[-1], e_sub(y, x))) for x, y in zip(w[0::2], w[1::2])] for w in W]
    pf.claims = [f[0] for f in F]
    if cheat == "claim":
        pf.claims[1] = e_add(pf.claims[1], ONE)
    mc.put(*pf.claims)
    mu = mc.get("mu")

    # ---- the opening, as whir.open_prove
    o = pf.opening = whir.Proof(roots=[polys[0][1].root])
    C, g = [lift(c) for c in polys[0][0]], ONE
    for other, _ in polys[1:]:
        g = e_mul(g, mu)
        C = [e_add(c, tuple(x * v % P for x in g)) for c, v in zip(C, other)]
    F = list(zip(*[whir.eval_table([c[t] for c in C]) for t in range(3)]))
    W, tree, out, done = eq_table(r), polys[0][1], Queries(), 0

    def sumcheck_round():
        nonlocal F, W, C, done
        c0 = c2 = ZERO
        for f0, f1, w0, w1 in zip(F[0::2], F[1::2], W[0::2], W[1::2]):
            c0, c2 = e_add(c0, e_mul(f0, w0)), e_add(c2, e_mul(e_sub(f1, f0), e_sub(w1, w0)))
        mc.put(c0, c2)
        a, done = mc.get(f"p{done}"), done + 1
        F = [e_add(x, e_mul(a, e_sub(y, x))) for x, y in zip(F[0::2], F[1::2])]
        W = [e_add(x, e_mul(a, e_sub(y, x))) for x, y in zip(W[0::2], W[1::2])]
        C = [e_add(x, e_mul(a, y)) for x, y in zip(C[0::2], C[1::2])]
        return c0, c2

    for i in range(R):
        o.sumcheck.append([sumcheck_round() for _ in range(wp.ks[i])])
        o.fold_nonces.append([])
        final, n_vars = i == R - 1, wp.vars_after(i)
        if final:
            if cheat == "final":
                C[1] = e_add(C[1], ONE)
            o.final_coeffs = list(C)
            mc.put(*C)
        else:
            if cheat == "fold":
                C[1] = e_add(C[1], ONE)
            nxt = whir.commit(H, C, wp, i + 1)
            o.roots.append(nxt.root)
            mc.put(*halves(nxt.root))
            z0 = mc.get(f"z0_{i}")
            o.ood.append([fold(C, pow_point(z0, n_vars))])
            mc.put(o.ood[-1][0])
        js = [mc.index(f"seed{i}", q, wp.depth(i)) for q in range(wp.queries[i])]
        o.leaves.append([tree.leaves[j] for j in js])
        o.paths.append([tree.path(j) for j in js])
        if i == 0:
            o.more_leaves = [[t.leaves[j] for _, t in polys[1:]] for j in js]
            o.more_paths = [[t.path(j) for _, t in polys[1:]] for j in js]
        round_queries(wp, mc, o, None, i, out, check=False)
        if not final:
            for g, z, _ in out.terms[-(wp.queries[i] + 1):]:
                W = [e_add(w, e_mul(g, x)) for w, x in zip(W, eq_table(pow_point(z, n_vars)))]
            tree = nxt
    o.final_sumcheck = [sumcheck_round() for _ in range(wp.m_final)]
    finish(wp, mc, out)
    return pf


def verify(air: Air, wp: whir.Params, prog: vm.Program, vk: tuple, publics: list, pf: Proof, strict: bool = True,
           bind=None) -> tuple:
    """Returns (the machine after its run, the queries' results), which the last circuit's witness is made of.
    strict=False: also for a proof whose checks fail (out.errors then lists them), if it has the right shape.
    bind: as finish takes it."""
    whir.check_shape(H, pf.opening, wp, more=2)
    D = air.degree
    def digest(d): return isinstance(d, tuple) and len(d) == 4 and all(isinstance(x, int) and 0 <= x < P for x in d)
    if not (wp.m == air.m and len(pf.roots) == 2 and all(map(digest, pf.roots)) and len(publics) == air.publics
            and all(isinstance(x, int) and 0 <= x < P for x in publics)
            and len(pf.zerocheck) == air.n and all(len(msg) == D and exts(msg) for msg in pf.zerocheck)
            and len(pf.evals) == len(air.evals) and exts(pf.evals)
            and len(pf.batching) == air.m and all(len(msg) == 2 and exts(msg) for msg in pf.batching)
            and len(pf.claims) == 3 and exts(pf.claims)):
        raise Reject("shape")
    mc = vm.Machine(prog, publics)
    mc.given["x"] = X
    if [mc.get(f"vk{t}") for t in range(4)] != [lift(x) for x in vk] or pf.opening.roots[0] != tuple(vk):
        raise Reject("constants")
    mc.put(*inputs(air, pf))
    out, tops = Queries(), [tuple(vk)] + pf.roots
    for i in range(wp.rounds):
        round_queries(wp, mc, pf.opening, tops, i, out)
    finish(wp, mc, out, bind)
    assert mc.done()
    out.errors += [name for name in ZEROS if mc.get(name) != ZERO]
    if strict and out.errors:
        raise Reject(out.errors[0])
    return mc, out


# ------------------------------------------------------------------ a small system, for the tests
def small() -> tuple:
    """(air, constants, stage 1, stage 2 as a function, publics): 16 rows, a constraint of degree 8, values read
    up to three rows back and two ahead, one extension column in stage 2."""
    import random
    rng, n = random.Random(5), 4
    N = 1 << n
    K, L = [rng.randrange(P) for _ in range(N)], [rng.randrange(1, P) for _ in range(N)]
    pub = [rng.randrange(P)]
    a = [K[(y - 3) % N] for y in range(N)]                                 # a(y) = K(y - 3)
    b = [pow(a[y], 7, P) * L[y] % P for y in range(N)]                     # b = a^7 L: degree 8
    d = [(b[(y + 2) % N] + pub[0]) % P for y in range(N)]                  # d(y) = b(y + 2) + public
    def stage2(alpha, gamma):                                              # g = alpha a + gamma d, an element
        g = [e_add(e_mul(alpha, lift(a[y])), e_mul(gamma, lift(d[y]))) for y in range(N)]
        h = [e_mul(g[(y - 1) % N], g[y]) for y in range(N)]                # h(y) = g(y - 1) g(y)
        return [[e[t] for e in col] for col in (g, h) for t in range(3)]
    evals = ((0, 0, 1, -3), (0, 1, 1, 0), (1, 0, 1, 0), (1, 1, 1, 0), (1, 1, 1, 2), (1, 2, 1, 0),
             (2, 0, 3, 0), (2, 0, 3, -1), (2, 3, 3, 0))
    E, T, CH = (lambda i: ("eval", i)), (lambda i: ("tmp", i)), (lambda i: ("challenge", i))
    code, k = [], iter(range(100, 200))
    def op(kind, x, y):
        code.append((kind, next(k), x, y))
        return T(code[-1][1])
    c1 = op("sub", E(2), E(0))                                             # a - K(-3)
    a2 = op("mul", E(2), E(2)); a4 = op("mul", a2, a2); a6 = op("mul", a4, a2); a7 = op("mul", a6, E(2))
    c2 = op("sub", E(3), op("mul", a7, E(1)))                              # b - a^7 L
    c3 = op("sub", E(5), op("add", E(4), ("public", 0)))                   # d - b(+2) - public
    c4 = op("sub", E(6), op("add", op("mul", CH(0), E(2)), op("mul", CH(1), E(5))))
    c5 = op("sub", E(8), op("mul", E(7), E(6)))
    acc = c5
    for c in (c4, c3, c2, c1):
        acc = op("add", op("mul", acc, CH(2)), c)
    op("mul", acc, ("number", 3))
    air = Air(n=n, widths=(2, 3, 6), evals=evals, code=tuple(code), publics=1, degree=degree(code))
    return air, [K, L], [a, b, d], stage2, pub


def small_case() -> tuple:
    """(air, wp, program, vk, constants, their commitment, stage 1, stage 2, publics) of the small system."""
    air, consts, stage1, stage2, pub = small()
    wp = whir.Params(m=air.m, log_blowup=2, ks=(3, 2), queries=(5, 4))
    committed = commit(air, wp, consts)
    vk = committed[1].root
    return air, wp, program(air, wp, vk), vk, consts, committed, stage1, stage2, pub


def invalid(case: tuple, pf: Proof):
    """Invalid proofs of a case: (name, proof, public values, constants' commitment, program)."""
    air, wp, prog, vk, consts, committed, stage1, stage2, pub = case
    def bump(e): return ((e[0] + 1) % P,) + tuple(e[1:])
    for name, change in {"a value": lambda p: p.evals.__setitem__(7, bump(p.evals[7])),
                         "a zerocheck message": lambda p: p.zerocheck[2].__setitem__(4, bump(p.zerocheck[2][4])),
                         "a batching message": lambda p: p.batching.__setitem__(3, (p.batching[3][0], bump(p.batching[3][1]))),
                         "a table's value": lambda p: p.claims.__setitem__(2, bump(p.claims[2])),
                         "a stage-2 leaf": lambda p: p.opening.more_leaves[1][1].__setitem__(0, (p.opening.more_leaves[1][1][0] + 1) % P),
                         "a stage-1 path": lambda p: p.opening.more_paths[0][0].__setitem__(0, p.opening.more_paths[0][0][0][::-1]),
                         "a stage root": lambda p: p.roots.__setitem__(0, bump(p.roots[0]))}.items():
        changed = copy.deepcopy(pf)
        change(changed)
        yield name, changed, pub, vk, prog
    yield "a public value", pf, [(pub[0] + 1) % P], vk, prog
    other = commit(air, wp, [consts[1], consts[0]])[1].root
    yield "other constants", pf, pub, other, prog
    yield "other constants' program", pf, pub, other, program(air, wp, other)
    wrong = [stage1[0], stage1[1], [(x + (y == 5)) % P for y, x in enumerate(stage1[2])]]
    yield "a trace that breaks a constraint on one row", prove(air, wp, prog, consts, committed, wrong, stage2, pub), pub, vk, prog
    for cheat in ("eval", "claim", "fold", "final"):
        yield f"a prover's wrong {cheat}", prove(air, wp, prog, consts, committed, stage1, stage2, pub, cheat), pub, vk, prog
    for name, change in whir.mutations(wp).items():
        if name != "commitment":
            yield (f"the opening's {name}", Proof(pf.roots, pf.zerocheck, pf.evals, pf.batching, pf.claims,
                                                  whir.mutated(pf.opening, change)), pub, vk, prog)


if __name__ == "__main__":
    import random
    rng = random.Random(2)
    rho, z = ([tuple(rng.randrange(P) for _ in range(3)) for _ in range(3)] for _ in range(2))
    for off in (-5, -1, 0, 1, 3, 6):
        want, eqr, eqz = ZERO, eq_table(rho), eq_table(z)
        for y in range(8):
            want = e_add(want, e_mul(eqr[y], eqz[(y + off) % 8]))
        assert shift_kernel(rho, z, off) == want, off
    air, wp, prog, vk, consts, committed, stage1, stage2, pub = small_case()
    assert air.degree == 8 and air.c == 3
    pf = prove(air, wp, prog, consts, committed, stage1, stage2, pub)
    verify(air, wp, prog, vk, pub, pf)
    why = {}
    for name, proof, publics, key, program_ in invalid((air, wp, prog, vk, consts, committed, stage1, stage2, pub), pf):
        try:
            verify(air, wp, program_, key, publics, proof)
        except Reject as e:
            why[name] = str(e)
        else:
            raise AssertionError(name)
    ops = Counter(r.op for r in prog.rows)
    print(f"2^{air.n} rows, {len(air.evals)} values, degree {air.degree}: the verifier's program has {len(prog.rows):,} "
          f"rows ({ops[vm.INPUT]} inputs, {ops[vm.SQUEEZE]} challenges); a proof of {pf.size():,} bytes verifies; "
          f"{len(why)} invalid ones rejected: " + ", ".join(f"{k} ({v})" for k, v in why.items()))
