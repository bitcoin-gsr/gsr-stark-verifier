"""Proves the last circuit's trace with one commitment: a zerocheck over the rows, then one WHIR opening.

The trace is one multilinear polynomial: row bits low, column bits high. The zerocheck's round polynomials leave
out their factor eq(tau, .), which the verifier knows. After it the prover sends the columns' values at the
sumcheck's point rho, and the next row's values of the columns a constraint reads there; where the constraints
read three columns only as one extension element, it sends that element (slots). Powers of a challenge theta
fold all of them into one claim sum_x trace(x) w(x) = v, with

    w(row, col) = a[col] eq(rho, row) + n[col] eq(rho, row - 1),

a and n the columns' coefficients for this row's values and the next row's. The verifier can evaluate w at a
point (weight_at), so one WHIR opening settles the claim.
"""
from __future__ import annotations

import whir
from circuit import Layout, Consts, Ext, clog2, col3, constraints, public
from gl import P, ZERO, ONE, lift, inv, e_add, e_sub, e_mul, e_scale, e_x
from whir import Reject, exts, flat, eq_table, horner

D = 7                     # degree of a round polynomial without its eq factor: that of the S-box constraints


def _vandermonde_inverse(d: int) -> list:
    """Coefficients from the values at 0 .. d."""
    n = d + 1
    m = [[pow(x, j, P) for j in range(n)] + [int(i == x) for i in range(n)] for x in range(n)]
    for i in range(n):
        piv = next(r for r in range(i, n) if m[r][i])
        m[i], m[piv] = m[piv], m[i]
        k = inv(m[i][i])
        m[i] = [x * k % P for x in m[i]]
        for r in range(n):
            if r != i and m[r][i]:
                f = m[r][i]
                m[r] = [(x - f * y) % P for x, y in zip(m[r], m[i])]
    return [row[n:] for row in m]


def combine(lam: tuple, scalar: list, wide: list) -> tuple:
    """All constraints as one value, by powers of lam: the wide ones as they are, the scalar ones in threes as
    v0 + X v1 + X^2 v2. On a row of the trace scalar values are in the base field, so a three vanishes only if
    each of them does."""
    vals = [v for _, v in scalar] + [ZERO] * 2
    acc = ZERO
    for v in reversed([v for _, v in wide] + [col3(vals[i:i + 3]) for i in range(0, len(scalar), 3)]):
        acc = e_add(e_mul(acc, lam), v)
    return acc


# ------------------------------------------------------------------ what is opened, and with which weights
def slots(lay: Layout) -> tuple:
    """What the prover sends of the row at the sumcheck's point, and of the next row: per value its exponent of
    theta and its columns, three of them for an extension element. Of the next row the constraints read the
    permutation's input as (in0..2, in3, in4..6, in7), the four cells after it and the elements."""
    at = lay.at
    def single(cols): return [(col, (col,)) for col in cols]
    elems = [(col, (col, col + 1, col + 2)) for col in range(at["zsq"], at["sb"], 4)]
    cur = single(range(at["zsq"])) + elems + single(range(at["sb"], lay.ncols))
    nxt = [(0, (0, 1, 2)), (3, (3,)), (4, (4, 5, 6)), (7, (7,))] + single(range(8, 12)) + elems
    return cur, nxt


def sent(group: list, row: list) -> list:
    return [col3([row[col] for col in cols]) if len(cols) == 3 else row[cols[0]] for _, cols in group]


def expand(group: list, vals: list, ncols: int) -> list:
    """A row for the constraints: an element in the first of its columns, which reads the same."""
    row = [ZERO] * ncols
    for (_, cols), v in zip(group, vals):
        row[cols[0]] = v
    return row


def coefficients(lay: Layout, theta: tuple) -> tuple:
    """Per column, its coefficient in the claim for this row's values and for the next row's: theta^exponent
    for a single value, that times 1, X, X^2 for an element's columns; the next row's times theta^C more, C
    the number of columns rounded up to a power of two. The unused columns after the last, which hold zeros,
    keep the pattern of single values: weight_at is simpler for it."""
    C = 1 << clog2(lay.ncols)
    tp, out = [ONE], []
    for _ in range(2 * C):
        tp.append(e_mul(tp[-1], theta))
    for group, off in zip(slots(lay), (0, C)):
        co = [ZERO] * C
        if not off:
            co[lay.ncols:] = tp[lay.ncols:C]
        for e, cols in group:
            x = tp[off + e]
            for col in cols:
                co[col], x = x, e_x(x)
        out.append(co)
    return out


def powers(lay: Layout, theta: tuple) -> tuple:
    """(theta^1 .. theta^4 and theta^gap by exponent, theta^C). gap: from the last single value read of the
    next row to the first element."""
    sq = [theta]
    for _ in range(clog2(lay.ncols)):
        sq.append(e_mul(sq[-1], sq[-1]))
    pw = {1: theta, 2: sq[1], 3: e_mul(sq[1], theta), 4: sq[2]}
    gap = lay.at["zsq"] - 11
    if gap not in pw:
        pw[gap] = e_mul(sq[gap.bit_length() - 1], pw[gap - (1 << (gap.bit_length() - 1))])
    return pw, sq[-1]


def batch(pw: dict, group: list, vals: list) -> tuple:
    """sum of theta^exponent * value by Horner's rule: the exponents start at 0 and rise by steps in pw."""
    acc, last = ZERO, group[-1][0]
    for (e, _), v in zip(reversed(group), reversed(vals)):
        if e != last:
            acc = e_mul(acc, pw[last - e])
        acc, last = e_add(acc, v), e
    assert last == 0
    return acc


def geometric(beta: tuple, h: list, bounds: tuple) -> tuple:
    """sum of beta^q eq(q, h) over all q, and over the q below each bound."""
    f0, f1, low = [], [], [ONE]
    for x in h:
        f0.append(e_sub(ONE, x))
        f1.append(e_mul(x, beta))
        low.append(e_mul(low[-1], e_add(f0[-1], f1[-1])))
        beta = e_mul(beta, beta)

    def below(bound):
        if bound >> len(h):
            return low[-1]
        acc, pre = ZERO, ONE
        for i in reversed(range(len(h))):
            if bound >> i & 1:
                acc = e_add(acc, e_mul(e_mul(pre, f0[i]), low[i]))
                pre = e_mul(pre, f1[i])
            else:
                pre = e_mul(pre, f0[i])
        return acc
    return low[-1], [below(k) for k in bounds]


def rows_weight(rho: list, x: list, same: tuple, nxt: tuple) -> tuple:
    """same * eq(rho, x) + nxt * sum over rows y of eq(rho, y) eq(x, y + 1), the last row followed by the first.
    From the lowest bit up: y + 1 flips y's trailing ones, then one zero, and keeps the rest."""
    for a, b in zip(rho, x):
        ab = e_mul(a, b)
        same = e_add(e_mul(same, e_add(e_sub(e_sub(ONE, a), b), e_add(ab, ab))), e_mul(nxt, e_sub(b, ab)))
        nxt = e_mul(nxt, e_sub(a, ab))
    return e_add(same, nxt)


def weight_at(lay: Layout, pw: dict, shift: tuple, rho: list, point: list) -> tuple:
    """The weight polynomial at a point, from the pattern of slots: the columns go in fours, and four number q
    has the coefficients theta^(4 q) times (1, theta, theta^2, theta^3) for four single values, (1, X, X^2, 0)
    for an element, and (1, X, X^2, theta^3) for an element and a value."""
    n, at = lay.n, lay.at
    assert at["in"] == 0 and at["b"] == 8 and at["zsq"] % 4 == 0 and at["sb"] % 4 == 0
    b0, b1 = point[n], point[n + 1]
    both = e_mul(b0, b1)
    e10, e01 = e_sub(b0, both), e_sub(b1, both)
    e00, last = e_sub(e_sub(ONE, b0), e01), e_mul(pw[3], both)
    elem = e_add(e00, e_add(e_x(e10), e_x(e_x(e01))))
    four = e_add(e_add(e00, e_mul(pw[1], e10)), e_add(e_mul(pw[2], e01), last))
    every, (s_in, s_nx, s_single, s_elem) = geometric(pw[4], point[n + 2:], (2, 3, at["zsq"] // 4, at["sb"] // 4))
    elems = e_mul(elem, e_sub(s_elem, s_single))            # the fours that hold an element: the same for both rows
    cur = e_add(e_mul(four, e_add(e_sub(every, s_elem), s_single)), elems)
    nxt = e_add(e_add(e_mul(e_add(elem, last), s_in), e_mul(four, e_sub(s_nx, s_in))), elems)
    return rows_weight(rho, point[:n], cur, e_mul(shift, nxt))


# ------------------------------------------------------------------ prover and verifier
def start(H, lay: Layout, cs: Consts, root):
    tr = H.Transcript()
    tr.absorb(cs.flat(lay))
    tr.absorb_digest(root)
    return tr


def next_claim(claim: tuple, tau: tuple, msg: list, r: tuple) -> tuple:
    """One round of the zerocheck. msg: the coefficients 1 .. D of the round polynomial t, which is without its
    factor eq(tau, .). The claim is (1 - tau) t(0) + tau t(1), which gives t(0); the next claim is t(r)."""
    rest = ZERO
    for x in msg:
        rest = e_add(rest, x)
    return horner([e_sub(claim, e_mul(tau, rest))] + msg, r)


def zerocheck(rows: list, tau: list, d: int, value, send) -> tuple:
    """The prover of: sum over the rows of eq(tau, row) * value(row) = 0. rows: a list of extension elements for
    each; value: of degree d in them. send(msg): gives a round's message (the coefficients 1 .. d of its
    polynomial, without the factor eq(tau, .); the verifier derives the constant one) and returns the round's
    challenge. Returns (the point, the rows' elements there)."""
    vinv, rho = _vandermonde_inverse(d), []
    for i in range(len(tau)):
        eqt, ys = eq_table(tau[i + 1:]), [ZERO] * (d + 1)
        for t in range(0, len(rows), 2):
            at, step = rows[t], [e_sub(y, x) for x, y in zip(rows[t], rows[t + 1])]
            for x in range(d + 1):
                ys[x] = e_add(ys[x], e_mul(eqt[t // 2], value(at)))
                at = [e_add(v, s) for v, s in zip(at, step)]
        msg = [ZERO] * d
        for j in range(d):
            for x in range(d + 1):
                msg[j] = e_add(msg[j], e_scale(vinv[j + 1][x], ys[x]))
        rho.append(send(msg))
        rows = [[e_add(x, e_mul(rho[-1], e_sub(y, x))) for x, y in zip(rows[t], rows[t + 1])] for t in range(0, len(rows), 2)]
    return rho, rows[0]


def small_params(lay: Layout) -> tuple:
    """(parameters, hash) for a quick proof of a small layout, with multiproofs and grinding as the real ones have."""
    return whir.Params(m=lay.n + clog2(lay.ncols), log_blowup=1, ks=(4, 4, 4), queries=(6, 5, 4), fold_pow=4,
                       query_pow=6, multi=True), whir.Sha(26)


def prove(lay: Layout, trace: list, cs: Consts, wp: whir.Params, H, shifted: list = None, cheat: str = "") -> dict:
    """The reference prover (fast.prove_last is the Rust one). shifted: a cheating prover's table of next rows, for
    the tests (default: the trace's own). cheat: as whir.open_prove takes it."""
    n, c, names, nc = lay.n, clog2(lay.ncols), lay.public, lay.ncols
    assert wp.m == n + c
    table = public(lay, cs).table()
    coeffs = whir.coeff_table([trace[r][col] if col < nc else 0 for col in range(1 << c) for r in range(1 << n)])
    tree = whir.commit(H, coeffs, wp, 0)
    tr = start(H, lay, cs, tree.root)
    tau = [tr.ext() for _ in range(n)]
    lam = tr.ext()

    def wide(v): return v if isinstance(v, tuple) else lift(v)
    def value(v): return combine(lam, *constraints(lay, Ext, v[:nc], v[nc:2 * nc], dict(zip(names, v[2 * nc:]))))
    msgs = []
    def send(msg):
        msgs.append(msg)
        tr.absorb(flat(msg))
        return tr.ext()
    nxt = trace if shifted is None else shifted          # a row: its cells, the next row's cells, public columns
    rows = [[lift(v) for v in trace[r] + nxt[(r + 1) % len(nxt)]] + [wide(table[k][r]) for k in names] for r in range(1 << n)]
    rho, at = zerocheck(rows, tau, D, value, send)
    cells, nxt = (sent(group, vals) for group, vals in zip(slots(lay), (at[:nc], at[nc:2 * nc])))
    tr.absorb(flat(cells) + flat(nxt))
    a, b = coefficients(lay, tr.ext())
    eqr = eq_table(rho)
    W = [e_add(e_mul(a[col], eqr[y]), e_mul(b[col], eqr[y - 1])) for col in range(1 << c) for y in range(1 << n)]
    return dict(sumcheck=msgs, cells=cells, next=nxt, opening=whir.open_prove(H, tr, wp, coeffs, W, tree, cheat))


def replay(lay: Layout, cs: Consts, proof: dict, wp: whir.Params, H, transcript=None) -> tuple:
    """The verifier's steps on a proof of the right shape: (the zerocheck's last claim, the constraints' value
    there, the opening's view). transcript: a suite whose transcript to use in place of H's."""
    msgs, cells, nxt, opening = proof["sumcheck"], proof["cells"], proof["next"], proof["opening"]
    this, following = slots(lay)
    tr = start(transcript or H, lay, cs, opening.roots[0])
    tau = [tr.ext() for _ in range(lay.n)]
    lam = tr.ext()
    claim, rho = ZERO, []
    for t, m in zip(tau, msgs):
        tr.absorb(flat(m))
        rho.append(tr.ext())
        claim = next_claim(claim, t, m, rho[-1])
    pub, _ = public(lay, cs).at(rho)
    rows = [expand(group, vals, lay.ncols) for group, vals in ((this, cells), (following, nxt))]
    value = combine(lam, *constraints(lay, Ext, rows[0], rows[1], pub))
    tr.absorb(flat(cells) + flat(nxt))
    pw, shift = powers(lay, tr.ext())
    v = e_add(batch(pw, this, cells), e_mul(shift, batch(pw, following, nxt)))
    return claim, value, whir.open_verify(H, tr, wp, opening, v, lambda point: weight_at(lay, pw, shift, rho, point))


def verify(lay: Layout, cs: Consts, proof: dict, wp: whir.Params, H) -> bool:
    """From the public constants and the proof alone."""
    msgs, cells, nxt = proof["sumcheck"], proof["cells"], proof["next"]
    this, following = slots(lay)
    whir.check_shape(H, proof["opening"], wp)
    if not (wp.m == lay.n + clog2(lay.ncols) and len(msgs) == lay.n and all(len(m) == D and exts(m) for m in msgs)
            and len(cells) == len(this) and len(nxt) == len(following) and exts(cells) and exts(nxt)
            and cs.well_formed(lay)):
        raise Reject("shape")
    claim, value, view = replay(lay, cs, proof, wp, H)
    if value != claim:
        raise Reject("constraints")
    if view.errors:
        raise Reject(view.errors[0])
    return True


def invalid(lay: Layout, cs: Consts, proof: dict):
    """Changed proofs and constants that the constraint check must refuse: (name, constants, proof)."""
    def bump(e): return ((e[0] + 1) % P,) + tuple(e[1:])
    def changed(key, k, f=bump): return {**proof, key: proof[key][:k] + [f(proof[key][k])] + proof[key][k + 1:]}
    yield "a cell value", cs, changed("cells", 40)
    yield "an element of three cells", cs, changed("cells", 13)
    yield "a next-row value", cs, changed("next", 9)
    yield "a zerocheck message", cs, changed("sumcheck", 2, lambda m: m[:3] + [bump(m[3])] + m[4:])
    flat_ = cs.flat(lay)
    for name, k in (("a public value", 0), ("the last public value", lay.npub - 1), ("a challenge of the big step", len(flat_) - 20),
                    ("the last constant", len(flat_) - 1)):
        yield name, Consts.unflat(lay, flat_[:k] + [flat_[k] ^ 1] + flat_[k + 1:]), proof     # a 32-bit word stays one


def size(lay: Layout, cs: Consts, proof: dict, H) -> dict:
    return dict(opening=proof["opening"].size(H.digest_bytes), sumcheck=24 * D * lay.n,
                values=24 * (len(proof["cells"]) + len(proof["next"])), constants=cs.size(lay))
