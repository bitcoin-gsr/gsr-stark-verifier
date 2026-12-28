"""WHIR opening over Goldilocks and its cubic extension, with a choice of hash.

A port of gsr-script-wrap/whir_ref.py (one polynomial) in plain Python. Merkle multiproofs and grinding are
parameters of the Sha suite, off by default.
The prover commits to a multilinear polynomial f in m variables, given by 2^m base-field monomial coefficients,
and proves sum_x f(x) w(x) = claim for a weight polynomial w that the verifier can evaluate at one point.
w = eq(r, .) makes this the evaluation f(r) = claim.

Two hash suites: Poseidon (field-native, for the proof that a circuit verifies) and Sha (for the proof that
Script verifies).

    python3 -B whir.py      # prove, verify and reject invalid proofs at toy parameters, both suites
"""
from __future__ import annotations

import copy
import hashlib
from dataclasses import dataclass, field

from gl import P, ZERO, ONE, lift, e_add, e_sub, e_mul, root, ntt, perm, sponge, node


# ------------------------------------------------------------------ polynomials
def eq_eval(a: list, b: list) -> tuple:
    acc = ONE
    for x, y in zip(a, b):
        xy = e_mul(x, y)
        acc = e_mul(acc, e_add(e_sub(e_sub(ONE, x), y), e_add(xy, xy)))
    return acc


def pow_point(z: tuple, n: int) -> list:
    out = []
    for _ in range(n):
        out.append(z)
        z = e_mul(z, z)
    return out


def horner(coeffs: list, z: tuple) -> tuple:
    acc = ZERO
    for c in reversed(coeffs):
        acc = e_add(e_mul(acc, z), c)
    return acc


def fold(coeffs: list, alphas: list) -> tuple:
    """sum_e coeffs[e] * prod(alphas[l] for the set bits l of e)."""
    c = list(coeffs)
    for a in alphas:
        c = [e_add(c[2 * t], e_mul(a, c[2 * t + 1])) for t in range(len(c) // 2)]
    return c[0]


def _transform(t: list, sign: int) -> list:
    t, step = list(t), 1
    while step < len(t):
        for s in range(0, len(t), 2 * step):
            for i in range(s + step, s + 2 * step):
                t[i] = (t[i] + sign * t[i - step]) % P
        step <<= 1
    return t


def eval_table(c: list) -> list:
    """Hypercube values of the multilinear polynomial with monomial coefficients c (integers)."""
    return _transform(c, 1)


def coeff_table(t: list) -> list:
    """Inverse of eval_table."""
    return _transform(t, -1)


def eq_table(point: list) -> list:
    """eq(point, x) for every x; point[0] pairs with the lowest index bit."""
    t = [ONE]
    for p in point:
        t = [e_mul(x, e_sub(ONE, p)) for x in t] + [e_mul(x, p) for x in t]
    return t


# ------------------------------------------------------------------ hash suites
class PoseidonTranscript:
    """Duplex sponge: absorbing overwrites the four rate elements and permutes; a challenge is the first three
    elements of the state, taken after a permutation that nothing has read yet."""

    def __init__(self):
        self.s, self.fresh = [0] * 8, False

    def absorb(self, elems):
        elems = list(elems) + [0] * (-len(elems) % 4)
        for c in range(0, len(elems), 4):
            self.s = perm(elems[c:c + 4] + self.s[4:])
        self.fresh = True

    absorb_digest = absorb

    def ext(self) -> tuple:
        if not self.fresh:
            self.s = perm(self.s)
        self.fresh = False
        return tuple(self.s[:3])

    def index(self, q: int, bits: int) -> int:
        """Query q's index: a side permutation whose capacity is the state's plus q + 1, so that its input is
        never an input of the main chain. The low bits of the first output, read as a number below p."""
        return perm([0, 0, 0, 0, (self.s[4] + q + 1) % P] + self.s[5:])[0] & ((1 << bits) - 1)


class Poseidon:
    name, digest_bytes = "poseidon", 32
    Transcript = PoseidonTranscript

    @staticmethod
    def leaf(vals): return tuple(sponge(list(vals) + [0] * (-len(vals) % 4)))
    @staticmethod
    def node(left, right): return tuple(node(left, right))


def _sha(b: bytes) -> bytes: return hashlib.sha256(b).digest()
def _bytes(elems) -> bytes: return b"".join(x.to_bytes(8, "little") for x in elems)


NONCE = 5                # bytes of a proof-of-work nonce: 2^40 tries, enough for 36 bits but with a chance of e^-16
CHUNK = None             # the most words a transcript absorbs in one hash; None: any number. regscript/ sets 60,
#                          since RegScript's hash takes 1,024 bytes (the Rust prover: ABSORB_CHUNK)


class ShaTranscript:
    """state <- SHA256(state || data) to absorb, state <- SHA256(state) to squeeze. A challenge coefficient is
    ten bytes of the state mod p: no residue is more than 1 + 2^-16 times as likely as another."""

    def __init__(self):
        self.state = _sha(b"last-circuit/v0")

    def absorb(self, elems):
        step = CHUNK or max(len(elems), 1)
        for k in range(0, max(len(elems), 1), step):
            self.state = _sha(self.state + _bytes(elems[k:k + step]))

    def absorb_digest(self, d: bytes): self.state = _sha(self.state + d)

    def ext(self) -> tuple:
        self.state = _sha(self.state)
        return tuple(int.from_bytes(self.state[10 * i:10 * i + 10], "little") % P for i in range(3))

    def index(self, q: int, bits: int) -> int:
        return int.from_bytes(_sha(self.state + q.to_bytes(4, "little"))[:8], "little") & ((1 << bits) - 1)

    def pow_ok(self, nonce: bytes, bits: int) -> bool:
        """Absorbs the nonce: the new state's first eight bytes, as a number, must be below 2^(64 - bits)."""
        self.absorb_digest(nonce)
        return int.from_bytes(self.state[:8], "little") >> (64 - bits) == 0

    def grind(self, bits: int, short: bool = False) -> bytes:
        """short: a nonce that misses by exactly one bit, for the tests."""
        base, n = self.state, 0
        assert bits <= 36
        while int.from_bytes(_sha(base + n.to_bytes(NONCE, "little"))[:8], "little") >> (64 - bits) != short:
            n += 1
        self.absorb_digest(n.to_bytes(NONCE, "little"))
        return n.to_bytes(NONCE, "little")


@dataclass(frozen=True)
class Sha:
    digest_bytes: int = 32
    name = "sha256"
    Transcript = ShaTranscript

    def leaf(self, vals): return _sha(_bytes(vals))[:self.digest_bytes]
    def node(self, left, right): return _sha(left + right)[:self.digest_bytes]


# ------------------------------------------------------------------ parameters and proof
@dataclass(frozen=True)
class Params:
    m: int                            # variables
    log_blowup: int
    ks: tuple                         # folding factor of each round; one committed oracle per round
    queries: tuple
    ood: int = 1                      # out-of-domain samples per non-final round
    fold_pow: int = 0                 # grinding bits after each sumcheck message of a folding round
    query_pow: int | tuple = 0        # grinding bits before each round's queries: one for all, or each round's
    multi: bool = False               # each round's paths: their top levels (top) as one multiproof (multi_open)

    def __post_init__(self):
        assert not isinstance(self.query_pow, tuple) or len(self.query_pow) == len(self.ks) and all(self.query_pow)
    def qpow(self, i): return self.query_pow[i] if isinstance(self.query_pow, tuple) else self.query_pow
    @property
    def rounds(self): return len(self.ks)
    @property
    def m_final(self): return self.m - sum(self.ks)
    def depth(self, i): return self.m + self.log_blowup - i - self.ks[i]
    def top(self, i): return top_levels(self.depth(i), self.queries[i]) if self.multi else 0
    def vars_after(self, i): return self.m - sum(self.ks[:i + 1])


@dataclass
class Proof:
    roots: list = field(default_factory=list)            # per round
    sumcheck: list = field(default_factory=list)         # per round: k pairs (c0, c2)
    ood: list = field(default_factory=list)              # per non-final round: `ood` answers
    leaves: list = field(default_factory=list)           # per round, per query: the leaf's base elements
    paths: list = field(default_factory=list)            # per round, per query: sibling digests, leaf upward,
    #                                                      below the top levels; then the top levels' multiproof
    final_coeffs: list = field(default_factory=list)
    final_sumcheck: list = field(default_factory=list)
    fold_nonces: list = field(default_factory=list)      # per round: one per sumcheck message (if fold_pow)
    nonces: list = field(default_factory=list)           # per round (if query_pow)
    more_leaves: list = field(default_factory=list)      # with several polynomials: per first-round query, the
    more_paths: list = field(default_factory=list)       # leaf and the path in each tree after the first

    def size(self, digest_bytes: int) -> int:
        ext = (2 * sum(len(s) for s in self.sumcheck) + sum(len(o) for o in self.ood) + len(self.final_coeffs)
               + 2 * len(self.final_sumcheck))
        leaves = sum(len(l) for r in self.leaves for l in r) + sum(len(l) for q in self.more_leaves for l in q)
        digests = sum(len(p) for r in self.paths for p in r) + sum(len(p) for q in self.more_paths for p in q)
        nonces = len(self.nonces) + sum(len(n) for n in self.fold_nonces)
        return 24 * ext + 8 * leaves + digest_bytes * (digests + len(self.roots)) + NONCE * nonces


class Tree:
    def __init__(self, H, leaves: list):
        self.leaves = leaves
        self.layers = [[H.leaf(l) for l in leaves]]
        while len(self.layers[-1]) > 1:
            l = self.layers[-1]
            self.layers.append([H.node(l[i], l[i + 1]) for i in range(0, len(l), 2)])
        self.root = self.layers[-1][0]

    def path(self, j: int) -> list:
        out = []
        for layer in self.layers[:-1]:
            out.append(layer[j ^ 1])
            j >>= 1
        return out


def top_levels(depth: int, queries: int) -> int:
    """The levels that a round's multiproof covers: below them the queries' paths rarely meet."""
    return min(depth, 2 * queries.bit_length() + 3)


def multi_levels(js: list, depth: int, sibling, join) -> list:
    """The queries' nodes level by level, as a multiproof's verifier finds them: the indices in order, each
    node joined to the next where that is its sibling, else to sibling(level, index of the node wanted). Equal
    indices stay apart, each with its own path. join(left, right) -> the parent; nodes are (index, value)."""
    nodes = sorted(js, key=lambda e: e[0])
    for lv in range(depth):
        up, t = [], 0
        while t < len(nodes):
            (j, h), nxt = nodes[t], nodes[t + 1] if t + 1 < len(nodes) else None
            if j % 2 == 0 and nxt and nxt[0] == j + 1:
                up.append((j >> 1, join(h, nxt[1])))
                t += 2
            else:
                sib = sibling(lv, j ^ 1)
                up.append((j >> 1, join(sib, h) if j & 1 else join(h, sib)))
                t += 1
        nodes = up
    return nodes


def multi_open(js: list, paths: list, depth: int) -> list:
    """The queries' paths as one multiproof: the siblings that multi_levels asks for, in its order."""
    known, out = {}, []
    for j, path in zip(js, paths):
        for lv, d in enumerate(path):
            known[lv, (j >> lv) ^ 1] = d
    multi_levels([(j, None) for j in js], depth, lambda lv, k: out.append(known[lv, k]), lambda *_: None)
    return out


def multi_ok(H, js: list, nodes: list, digests: list, root, depth: int) -> bool:
    """The nodes at the indices lead to the root, with every digest of the multiproof and no more."""
    rest = list(reversed(digests))
    try:
        top = multi_levels(list(zip(js, nodes)), depth, lambda lv, k: rest.pop(), H.node)
    except IndexError:                                  # too few digests
        return False
    return not rest and all(h == root for _, h in top)


def round_paths(pr: Params, i: int, js: list, paths: list) -> list:
    """A round's paths as the proof holds them: with Params.multi each below the top levels, then their multiproof."""
    if not pr.multi:
        return paths
    low = pr.depth(i) - pr.top(i)
    return [p[:low] for p in paths] + [multi_open([j >> low for j in js], [p[low:] for p in paths], pr.top(i))]


def climb(H, h, j: int, path: list):
    """The node that h at index j and the siblings of its path lead to."""
    for sib in path:
        h = H.node(sib, h) if j & 1 else H.node(h, sib)
        j >>= 1
    return h


def merkle_ok(H, leaf: list, j: int, path: list, root) -> bool:
    """The leaf and its path lead to the root."""
    return climb(H, H.leaf(leaf), j, path) == root


def commit(H, c: list, pr: Params, i: int) -> Tree:
    """c: the round's coefficients, integers or extension elements. Leaf j holds the 2^k coefficients of the
    polynomial through the oracle's values on the coset w^j <zeta>, so that folding a leaf is one multilinear
    evaluation: with f(X) = sum_e X^e h_e(X^(2^k)) they are h_e(root(depth)^j)."""
    k, depth = pr.ks[i], pr.depth(i)
    lanes = [[x] for x in c] if isinstance(c[0], int) else c
    cols = []
    for lane in range(len(lanes[0])):                  # every first coordinate, then every second: the fold's
        for e in range(1 << k):                        # weights are then a row's factor times a column's
            sub = lanes[e::1 << k]
            cols.append(ntt([x[lane] for x in sub] + [0] * ((1 << depth) - len(sub)), depth))
    return Tree(H, [[col[j] for col in cols] for j in range(1 << depth)])


def flat(elems) -> list: return [x for e in elems for x in e]


# ------------------------------------------------------------------ prover
def open_prove(H, tr, pr: Params, coeffs: list, W: list, tree: Tree, cheat: str = "") -> Proof:
    """coeffs: the committed polynomial, tree: its commitment (absorbed by the caller), W: the weight's values
    on the hypercube. cheat: "fold" commits to a wrong folded oracle, "final" sends a wrong final polynomial,
    "final fold" one that only its own check catches, "work" and "fold work" a nonce one bit short."""
    pf = Proof(roots=[tree.root])
    C = [lift(c) for c in coeffs]
    F = list(zip(*[eval_table([c[t] for c in C]) for t in range(3)]))

    def sumcheck_round(grind=0):
        nonlocal F, W, C
        c0, c2 = [0, 0, 0], [0, 0, 0]
        for f0, f1, w0, w1 in zip(F[0::2], F[1::2], W[0::2], W[1::2]):
            a, b = e_mul(f0, w0), e_mul(e_sub(f1, f0), e_sub(w1, w0))
            for t in range(3):
                c0[t] += a[t]
                c2[t] += b[t]
        msg = (tuple(x % P for x in c0), tuple(x % P for x in c2))
        tr.absorb(msg[0] + msg[1])
        if grind:
            pf.fold_nonces[-1].append(tr.grind(grind, cheat == "fold work" and not pf.fold_nonces[0]))
        a = tr.ext()
        F = [e_add(x, e_mul(a, e_sub(y, x))) for x, y in zip(F[0::2], F[1::2])]
        W = [e_add(x, e_mul(a, e_sub(y, x))) for x, y in zip(W[0::2], W[1::2])]
        C = [e_add(x, e_mul(a, y)) for x, y in zip(C[0::2], C[1::2])]
        return msg

    for i in range(pr.rounds):
        pf.fold_nonces.append([])
        pf.sumcheck.append([sumcheck_round(pr.fold_pow) for _ in range(pr.ks[i])])
        final, n_vars = i == pr.rounds - 1, pr.vars_after(i)
        if final:
            if cheat == "final":
                C[1] = e_add(C[1], ONE)
            if cheat == "final fold":       # the sum of F W stays as it is, so the final sumcheck still holds
                F[0], F[1] = e_add(F[0], W[1]), e_sub(F[1], W[0])
                C = list(zip(*[coeff_table([f[t] for f in F]) for t in range(3)]))
            pf.final_coeffs = list(C)
            tr.absorb(flat(C))
        else:
            if cheat == "fold":
                C[1] = e_add(C[1], ONE)
            nxt = commit(H, C, pr, i + 1)
            pf.roots.append(nxt.root)
            tr.absorb_digest(pf.roots[-1])
            z0s = [tr.ext() for _ in range(pr.ood)]
            pf.ood.append([fold(C, pow_point(z0, n_vars)) for z0 in z0s])
            tr.absorb(flat(pf.ood[-1]))
        if pr.query_pow:
            pf.nonces.append(tr.grind(pr.qpow(i), cheat == "work" and final))
        omega = root(pr.depth(i))
        js = [tr.index(q, pr.depth(i)) for q in range(pr.queries[i])]
        pf.leaves.append([tree.leaves[j] for j in js])
        pf.paths.append(round_paths(pr, i, js, [tree.path(j) for j in js]))
        if not final:
            gamma = tr.ext()
            g = ONE
            for z in z0s + [lift(pow(omega, j, P)) for j in js]:
                g = e_mul(g, gamma)
                W = [e_add(w, e_mul(g, x)) for w, x in zip(W, eq_table(pow_point(z, n_vars)))]
            tree = nxt
    pf.final_sumcheck = [sumcheck_round() for _ in range(pr.m_final)]
    return pf


def prove(H, coeffs: list, pr: Params, cheat: str = "") -> tuple:
    """Commit to one polynomial and open it at a transcript-chosen point. Returns (proof, claimed value).
    cheat "sigma" claims a wrong value."""
    assert len(coeffs) == 1 << pr.m and pr.m_final >= 0
    tr = H.Transcript()
    tree = commit(H, coeffs, pr, 0)
    tr.absorb_digest(tree.root)
    r = [tr.ext() for _ in range(pr.m)][::-1]
    W = eq_table(r)
    sigma = ZERO
    for f, w in zip(eval_table(coeffs), W):
        sigma = e_add(sigma, tuple(f * x % P for x in w))
    if cheat == "sigma":
        sigma = e_add(sigma, ONE)
    tr.absorb(sigma)
    return open_prove(H, tr, pr, coeffs, W, tree, cheat), sigma


# ------------------------------------------------------------------ verifier
class Reject(Exception):
    pass


def exts(xs) -> bool:
    return all(isinstance(e, tuple) and len(e) == 3 and all(isinstance(x, int) and 0 <= x < P for x in e) for e in xs)


def check_shape(H, pf: Proof, pr: Params, more: int = 0) -> None:
    """more: the number of polynomials after the first."""
    R = pr.rounds
    sha = H.name == "sha256"
    def nonce(x): return isinstance(x, bytes) and len(x) == NONCE
    digest = (lambda d: isinstance(d, bytes) and len(d) == H.digest_bytes) if sha else \
             (lambda d: isinstance(d, tuple) and len(d) == 4 and all(0 <= x < P for x in d))
    assert sha or not (pr.fold_pow or pr.query_pow or pr.multi)
    assert not (more and pr.multi)
    ok = (len(pf.roots) == R and all(map(digest, pf.roots))
          and (len(pf.fold_nonces) == R and all(len(n) == pr.ks[i] and all(map(nonce, n))
                                                 for i, n in enumerate(pf.fold_nonces)) if pr.fold_pow
               else not any(pf.fold_nonces))
          and (len(pf.nonces) == R and all(map(nonce, pf.nonces)) if pr.query_pow else not pf.nonces)
          and len(pf.sumcheck) == R and all(len(s) == pr.ks[i] for i, s in enumerate(pf.sumcheck))
          and all(len(msg) == 2 and exts(msg) for s in pf.sumcheck + [pf.final_sumcheck] for msg in s)
          and len(pf.ood) == R - 1 and all(len(o) == pr.ood and exts(o) for o in pf.ood)
          and len(pf.leaves) == len(pf.paths) == R
          and all(len(pf.leaves[i]) == pr.queries[i] and len(pf.paths[i]) == pr.queries[i] + pr.multi for i in range(R))
          and all(len(l) == (1 if i == 0 else 3) << pr.ks[i] and all(0 <= x < P for x in l)
                  for i in range(R) for l in pf.leaves[i])
          and all(len(p) == pr.depth(i) - pr.top(i) for i in range(R) for p in pf.paths[i][:pr.queries[i]])
          and all(digest(d) for i in range(R) for p in pf.paths[i] for d in p)
          and len(pf.more_leaves) == len(pf.more_paths) == (pr.queries[0] if more else 0)
          and all(len(ls) == len(ps) == more and all(len(l) == 1 << pr.ks[0] and all(0 <= x < P for x in l) for l in ls)
                  and all(len(p) == pr.depth(0) and all(digest(d) for d in p) for p in ps)
                  for ls, ps in zip(pf.more_leaves, pf.more_paths))
          and len(pf.final_coeffs) == 1 << pr.m_final and exts(pf.final_coeffs)
          and len(pf.final_sumcheck) == pr.m_final)
    if not ok:
        raise Reject("shape")


@dataclass
class View:
    """What the verifier derived, for the circuit that repeats it. errors: the checks that failed."""
    point: list = field(default_factory=list)       # all sumcheck challenges, in variable order
    z0s: list = field(default_factory=list)         # per non-final round (the first out-of-domain point)
    gammas: list = field(default_factory=list)
    caps: list = field(default_factory=list)        # per round: the sponge capacity the indices come from
    sums: list = field(default_factory=list)        # per non-final round: sum over the queries of g * y
    weight: tuple = ZERO                            # sum over all out-of-domain and query terms
    finals: list = field(default_factory=list)      # per query of the last round: the final polynomial there, less
    last: tuple = ()                                # the leaf's fold; the two sides of the final check
    errors: list = field(default_factory=list)


def open_verify(H, tr, pr: Params, pf: Proof, claim: tuple, weight) -> View:
    """weight(point): the weight polynomial at the sumcheck's point. The caller has checked the proof's shape
    and absorbed pf.roots[0]."""
    v, point, terms = View(), [], []

    def sumcheck_step(msg, nonce=None):
        nonlocal claim
        c0, c2 = msg
        tr.absorb(c0 + c2)
        if nonce and not tr.pow_ok(nonce, pr.fold_pow):
            v.errors.append("proof of work")
        a = tr.ext()
        c1 = e_sub(e_sub(claim, e_add(c0, c0)), c2)
        claim = e_add(c0, e_mul(a, e_add(c1, e_mul(a, c2))))
        point.append(a)
        return a

    for i in range(pr.rounds):
        alphas = [sumcheck_step(msg, pf.fold_nonces[i][t] if pr.fold_pow else None) for t, msg in enumerate(pf.sumcheck[i])]
        final = i == pr.rounds - 1
        if final:
            tr.absorb(flat(pf.final_coeffs))
        else:
            tr.absorb_digest(pf.roots[i + 1])
            z0s = [tr.ext() for _ in range(pr.ood)]
            tr.absorb(flat(pf.ood[i]))
        if pr.query_pow and not tr.pow_ok(pf.nonces[i], pr.qpow(i)):
            v.errors.append("proof of work")
        v.caps.append(tuple(tr.s[4:]) if hasattr(tr, "s") else None)
        omega = root(pr.depth(i))
        ys, zs, js, nodes, low = [], [], [], [], pr.depth(i) - pr.top(i)
        for q in range(pr.queries[i]):
            j = tr.index(q, pr.depth(i))
            leaf = pf.leaves[i][q]
            if pr.multi:
                js.append(j >> low)
                nodes.append(climb(H, H.leaf(leaf), j, pf.paths[i][q]))
            elif not merkle_ok(H, leaf, j, pf.paths[i][q], pf.roots[i]):
                v.errors.append("merkle")
            vals = [lift(x) for x in leaf] if i == 0 else [tuple(leaf[e::len(leaf) // 3]) for e in range(len(leaf) // 3)]
            ys.append(fold(vals, alphas))
            zs.append(lift(pow(omega, j, P)))
        if pr.multi and not multi_ok(H, js, nodes, pf.paths[i][-1], pf.roots[i], pr.top(i)):
            v.errors.append("merkle")
        if final:
            v.finals = [e_sub(horner(pf.final_coeffs, z), y) for y, z in zip(ys, zs)]
            if any(d != ZERO for d in v.finals):
                v.errors.append("final polynomial")
        else:
            gamma = tr.ext()
            g, total = ONE, ZERO
            for n, (y, z) in enumerate(zip(pf.ood[i] + ys, z0s + zs)):
                g = e_mul(g, gamma)
                claim = e_add(claim, e_mul(g, y))
                if n >= pr.ood:
                    total = e_add(total, e_mul(g, y))
                terms.append((g, z, len(point)))
            v.z0s.append(z0s[0])
            v.gammas.append(gamma)
            v.sums.append(total)
    beta = [sumcheck_step(msg) for msg in pf.final_sumcheck]
    for coef, z, start in terms:
        v.weight = e_add(v.weight, e_mul(coef, eq_eval(pow_point(z, pr.m - start), point[start:])))
    v.last = (e_mul(fold(pf.final_coeffs, beta), e_add(weight(point), v.weight)), claim)
    if v.last[0] != v.last[1]:
        v.errors.append("final check")
    v.point = point
    return v


def view(H, pf: Proof, sigma: tuple, pr: Params) -> View:
    tr = H.Transcript()
    check_shape(H, pf, pr)
    tr.absorb_digest(pf.roots[0])
    r = [tr.ext() for _ in range(pr.m)][::-1]
    tr.absorb(sigma)
    return open_verify(H, tr, pr, pf, sigma, lambda point: eq_eval(r, point))


def verify(H, pf: Proof, sigma: tuple, pr: Params) -> bool:
    errors = view(H, pf, sigma, pr).errors
    if errors:
        raise Reject(errors[0])
    return True


# ------------------------------------------------------------------ invalid proofs and self-test
def test_coeffs(m: int) -> list:
    return [int.from_bytes(_sha(b"coeff%d" % i)[:8], "little") % P for i in range(1 << m)]


def mutations(pr: Params) -> dict:
    """Single changes to a valid (proof, sigma)."""
    def bump(e): return ((e[0] + 1) % P,) + tuple(e[1:])
    def other(d): return bytes([d[0] ^ 1]) + d[1:] if isinstance(d, bytes) else bump(d)
    last = pr.rounds - 1
    muts = {
        "round-0 leaf": lambda b: b.leaves[0][1].__setitem__(2, (b.leaves[0][1][2] + 1) % P),
        "last-round leaf": lambda b: b.leaves[last][0].__setitem__(1, (b.leaves[last][0][1] + 1) % P),
        "merkle path": lambda b: (lambda p: p.__setitem__(1, other(p[1])))(b.paths[0][0] if len(b.paths[0][0]) > 1 else b.paths[0][-1]),
        "commitment": lambda b: b.roots.__setitem__(0, other(b.roots[0])),
        "final coefficient": lambda b: b.final_coeffs.__setitem__(1, bump(b.final_coeffs[1])),
        "sumcheck message": lambda b: b.sumcheck[last].__setitem__(0, (bump(b.sumcheck[last][0][0]), b.sumcheck[last][0][1])),
    }
    if pr.m_final:
        muts["final sumcheck"] = lambda b: b.final_sumcheck.__setitem__(0, (b.final_sumcheck[0][0], bump(b.final_sumcheck[0][1])))
    if pr.query_pow:
        muts["nonce"] = lambda b: b.nonces.__setitem__(last, bytes(NONCE) if b.nonces[last][0] else b"\1" + bytes(NONCE - 1))
    if pr.fold_pow:
        muts["sumcheck nonce"] = lambda b: b.fold_nonces[0].__setitem__(0, bytes(NONCE) if b.fold_nonces[0][0][0] else b"\1" + bytes(NONCE - 1))
    if pr.multi:
        muts["multiproof short of a digest"] = lambda b: b.paths[last][-1].pop()
        muts["multiproof with a digest more"] = lambda b: b.paths[last][-1].append(b.paths[last][-1][0])
        muts["multiproof's last digest"] = lambda b: b.paths[last][-1].__setitem__(-1, other(b.paths[last][-1][-1]))
    if pr.rounds > 1:
        muts["ood answer"] = lambda b: b.ood[0].__setitem__(0, bump(b.ood[0][0]))
        muts["later commitment"] = lambda b: b.roots.__setitem__(1, other(b.roots[1]))
    return muts


def mutated(pf: Proof, change) -> Proof:
    bad = copy.deepcopy(pf)
    change(bad)
    return bad


ALONE = {"final fold": "final polynomial", "work": "proof of work", "fold work": "proof of work"}


def cheats(pr: Params) -> list:
    """The cheating provers there are for these parameters. Those in ALONE fail that one check only."""
    return (["sigma", "final"] + ["fold"] * (pr.rounds > 1)                              # one round folds nothing
            + ["final fold"] * (pr.m_final > 0) + ["work"] * bool(pr.query_pow) + ["fold work"] * bool(pr.fold_pow))


def invalid(H, pr: Params, pf: Proof, sigma: tuple):
    """Invalid (name, proof, sigma)s made from a valid pair."""
    yield "sigma", pf, e_add(sigma, ONE)
    for name, change in mutations(pr).items():
        yield name, mutated(pf, change), sigma
    for cheat in cheats(pr):
        bad, s = prove(H, test_coeffs(pr.m), pr, cheat)
        assert cheat not in ALONE or view(H, bad, s, pr).errors == [ALONE[cheat]], cheat
        yield f"prover cheats on {cheat}", bad, s


TOY = Params(m=10, log_blowup=2, ks=(3, 3, 2), queries=(4, 3, 3))


def selftest(H, pr: Params) -> None:
    coeffs = test_coeffs(pr.m)
    pf, sigma = prove(H, coeffs, pr)
    assert verify(H, pf, sigma, pr)
    rejected = []

    def must_reject(name, bad, s):
        try:
            verify(H, bad, s, pr)
        except Reject as e:
            rejected.append(f"{name} ({e})")
        else:
            raise AssertionError(f"{H.name}: accepted an invalid proof: {name}")

    for name, bad, s in invalid(H, pr, pf, sigma):
        must_reject(name, bad, s)
    print(f"{H.name}: valid proof accepted ({pf.size(H.digest_bytes):,} bytes), {len(rejected)} invalid ones rejected")


if __name__ == "__main__":
    selftest(Poseidon, TOY)
    selftest(Sha(), TOY)
    selftest(Sha(), Params(m=9, log_blowup=2, ks=(4, 3), queries=(5, 4), ood=2))
    selftest(Sha(26), Params(m=10, log_blowup=2, ks=(3, 3, 2), queries=(4, 3, 3), fold_pow=4, query_pow=8))
    selftest(Sha(25), Params(m=10, log_blowup=2, ks=(3, 3, 2), queries=(3, 2, 2), fold_pow=4, query_pow=(8, 6, 7), multi=True))
