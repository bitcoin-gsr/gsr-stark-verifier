#!/usr/bin/env python3
"""Size of the small last circuit of a two-step wrapper, and what its proof would weigh in Script.

    python3 -I -B last_stage.py          # the tables of wrapper/RESULTS.md
    python3 -B last_stage.py check       # the operation count against the reference verifier's own calls (numpy)

The big step proves "ZisK's proof verifies" with WHIR over Goldilocks^3 and Poseidon2 trees. The last circuit
verifies that proof. count() lists what that takes, following gsr-script-wrap's whir_ref.py (unpublished) line by line;
cells() prices it as rows of an AIR. Counts are exact for the protocol; cell prices and the layout are assumptions.
"""
from __future__ import annotations

import itertools
import math
import sys
from collections import Counter
from dataclasses import replace
from multiprocessing import Pool
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import whir_model as wm  # noqa: E402

FIELD = wm.FIELDS["Goldilocks^3"]
EXT = 3                 # base-field elements per challenge-field element
# The last proof's opening by security: log2 blowup, folding, queries, grinding bits after each folding message,
# and before each round's queries. The queries are the fewest that reach the bits at that blowup and grinding
# (wrapper/security.py search): at 100 bits under the agreement bound that is machine checked, at 128 under
# BCHKS25's. Each round grinds what lets it drop a query for the least work; RESULTS.md has the other trades of
# prover time for bytes.
LAST = {100: (12, (5, 4, 4, 3), (11, 9, 7, 6), 28, (35, 29, 34, 35)), 128: (12, (5, 4, 4, 3), (16, 12, 10, 9), 28, (33, 33, 34, 30))}
DIGEST = {100: 25, 128: 32}     # bytes of the last proof's SHA-256 digests: 100 or 128 bits against collisions
BIG = 26                # log2 cells of the big step: ZisK's last stage is 2^25.8 (wrapper.py)

# ---- the big step's own argument, sized like ZisK's last stage (read from its key by hand, 2026-12-26):
# 649 column values, a constraint program of 1,534 ext x ext and 392 ext x base multiplications, 18 sumcheck rounds
ARG_EVALS, ARG_EE, ARG_EB, ARG_ROUNDS, ARG_DEGREE = 649, 1_534, 392, 18, 4

# ---- prices in cells of the last circuit (assumptions, see ../RESULTS.md)
RATE = 4                # Poseidon2 over Goldilocks, width 8: 4 elements absorbed per permutation, 4-element digests
PERM = {7: 94, 3: 180}  # one permutation as one row: 8 inputs, 8 full rounds x 8 and 22 partial rounds x 1 S-box
#                         outputs; with constraints of degree 3 each S-box needs one more cell
EE, EB, BB, BITS = 6, 4, 1, 64   # a multiplication's result plus copied operands; one 64-bit decomposition
LAYOUT = 1.5            # unused cells of a fixed row layout and padding (1.25 to 2)


def count(ks, queries, m, log_blowup, ood, trees, fold_pow, query_pow, batch_pow, caps=None) -> Counter:
    """What whir_ref.whir_verify does, by kind. Hash inputs are counted in base-field elements of the big step
    (a digest is RATE of them): absorb:n and leaf:n are calls on n elements."""
    c = Counter()
    caps = caps or (0,) * len(ks)
    depth = lambda i: m + log_blowup - i - ks[i]          # noqa: E731
    m_final = m - sum(ks)
    if trees > 1:
        c["pow"] += bool(batch_pow)
        c["squeeze"] += 1
        c["ee"] += 2 * (trees - 1)
    terms, done = [], 0                                    # (is out-of-domain, variables left) per weight term

    def sumcheck(grind):
        c[f"absorb:{2 * EXT}"] += 1
        c["pow"] += bool(grind)
        c["squeeze"] += 1
        c["ee"] += 2

    for i, k in enumerate(ks):
        for _ in range(k):
            sumcheck(fold_pow)
        done += k
        final = i == len(ks) - 1
        if final:
            c[f"absorb:{EXT << m_final}"] += 1
        else:
            c[f"absorb:{RATE << caps[i + 1]}"] += 1
            c["squeeze"] += ood
            c[f"absorb:{EXT}"] += ood
        c["pow"] += bool(query_pow)
        q = queries[i]
        c["index"] += q
        c["bb_exp"] += q * depth(i)                        # z = omega^j from the index bits
        leaf = (1 << k) * (1 if i == 0 else EXT)
        c[f"leaf:{leaf}"] += q * (trees if i == 0 else 1)
        c["node"] += q * (depth(i) - caps[i]) * (trees if i == 0 else 1)
        if i == 0:                                         # base-field leaves: the first level is ext x base
            c["eb"] += q * trees * (1 << k - 1)
            c["ee"] += q * trees * ((1 << k - 1) - 1) + q * (trees - 1) * 2
        else:
            c["ee"] += q * ((1 << k) - 1)
        if final:
            c["eb"] += q << m_final                        # the final polynomial at z
        else:
            c["squeeze"] += 1
            c["ee"] += 2 * (ood + q)
            terms += [(True, m - done)] * ood + [(False, m - done)] * q
    for _ in range(m_final):
        sumcheck(0)
    c["ee"] += 2 * m                                       # eq(r, point)
    for is_ood, n in terms:                                # coefficient * eq(powers of z, point)
        c["ee" if is_ood else "bb_sq"] += n
        c["ee" if is_ood else "eb"] += n
        c["ee"] += n + 1
    c["ee"] += 1 << m_final                                # the final polynomial at beta, and the last product
    return c


def argument() -> Counter:
    """The big step's constraint check around the opening: column values, their batching, one sumcheck."""
    c = Counter({f"absorb:{ARG_EVALS * EXT}": 1, "ee": ARG_EE + ARG_EVALS + ARG_ROUNDS * ARG_DEGREE, "eb": ARG_EB,
                 f"absorb:{ARG_DEGREE * EXT}": ARG_ROUNDS, "squeeze": ARG_ROUNDS + 2})
    return c


def permutations(c: Counter) -> int:
    n = c["node"] + c["pow"] + c["squeeze"] + c["index"]        # each query derives its own index
    for key, calls in c.items():
        if ":" in key:
            n += calls * math.ceil(int(key.split(":")[1]) / RATE)
    return n


def cells(c: Counter, degree: int = 7) -> dict:
    perms = permutations(c)
    hashing = perms * PERM[degree]
    arith = (c["ee"] * EE + c["eb"] * EB + (c["bb_exp"] + c["bb_sq"]) * BB + (c["index"] + c["pow"]) * BITS)
    return dict(perms=perms, mults=c["ee"] + c["eb"], hashing=hashing, arith=arith, work=hashing + arith,
                log2=math.log2((hashing + arith) * LAYOUT))


def big_step(args):
    """The big step's parameters with the smallest last circuit: no grinding, since Poseidon2 grinds slowly."""
    lam, blowup, trees = args
    best = None
    for k0, k in itertools.product((2, 3, 4, 5, 6), (2, 3, 4, 5)):
        d = wm.design(FIELD, BIG, blowup, k0, k, lam, fold_pow=0, query_pow=0, w=trees)
        if d is None:
            continue
        c = count(d.ks, d.queries, BIG, blowup, d.ood_samples, trees, 0, 0, 0) + argument()
        row = dict(lam=lam, blowup=blowup, trees=trees, ks=d.ks, queries=d.queries, **cells(c))
        if best is None or row["work"] < best["work"]:
            best = row
    return best


def last_design(h: int, lam: int, trees: int, grind: int):
    """(proof bytes, parameters) of the smallest opening at blowup 2^8."""
    digest = 26 if lam == 100 else 32
    best = None
    for k0, k in itertools.product((2, 3, 4, 5), (3, 4, 5)):
        d = wm.design(FIELD, h, 8, k0, k, lam, fold_pow=grind, query_pow=grind, w=trees)
        if d is None:
            continue
        proof = wm.proof_bytes(replace(d, w=1), digest, trees0=trees)["total"]
        if best is None or proof < best[0]:
            best = (proof, d)
    return best


def last_proof(h: int, lam: int, trees: int, grind: int, columns: int = 128, script: int = 5_000,
               circuit: dict = None, mults: int = 600, mul_varops: int = None) -> dict:
    """Script weight of the last circuit's proof: one WHIR opening at blowup 2^8 plus what the circuit adds.
    circuit, mults: the circuit's own bytes and the verifier's multiplications for it, where measured
    (wrapper/last-circuit/size.py); otherwise the assumptions below. mul_varops: the cost of one extension-field
    multiplication, if not the model's estimate."""
    digest = 26 if lam == 100 else 32
    best = last_design(h, lam, trees, grind)
    if best is None:
        return None
    proof, d = best
    rows = h - math.ceil(math.log2(columns))
    extras = circuit or dict(column_values=(columns + 16) * 8 * EXT,   # every column, 16 also at the next row
                             sumcheck=rows * 8 * 8 * EXT,              # degree 8: S-boxes of degree 7 times eq
                             constants=60 * 8 * EXT + 68 * 8)          # the challenges, ZisK's 68 publics
    extras = dict(extras, script=script)
    f = replace(FIELD, mul_varops=mul_varops or FIELD.mul_varops)
    words = (sum(extras.values()) - script) / 4                     # the circuit's proof data is range-checked too
    floor = (wm.varops(replace(d, w=1, field=f), digest)["floor_wu"]
             + round((mults * f.mul_varops + words * wm.PARSE_PER_WORD) * wm.GLUE * wm.VAROPS_MEASURED / 10_000))
    pows = sum(d.ks) + len(d.ks) + (trees > 1)
    return dict(weight=proof + sum(extras.values()) + wm.PROTO_SCRIPT + wm.TX_OVERHEAD, opening=proof,
                extras=sum(extras.values()), floor=floor, queries=d.queries, hashes=pows << grind)


def check():
    """count() against the reference verifier's own multiplications and hash calls, on real toy proofs."""
    import numpy as np
    import whir_ref as ref
    calls = Counter()
    sha, e_mul = ref.sha, ref.e_mul
    ref.sha = lambda b: (calls.update(sha=1), sha(b))[1]
    ref.e_mul = lambda a, b: (calls.update(mul=1), e_mul(a, b))[1]

    def same(pr, c, pre_mul=0, pre_sha=0):
        ref_mul = c["ee"] + c["eb"] + c["bb_sq"]
        ref_sha = sum(v for k, v in c.items() if ":" in k or k in ("pow", "squeeze", "index", "node"))
        ok = (calls["mul"], calls["sha"]) == (ref_mul + pre_mul, ref_sha + pre_sha)
        print(f"{'ok ' if ok else 'MISMATCH'} trees={pr.trees} ks={pr.ks} queries={pr.queries}: counted {ref_mul + pre_mul} "
              f"multiplications and {ref_sha + pre_sha} hashes, the verifier made {calls['mul']} and {calls['sha']}")
        return ok

    ok = True
    toy2 = dict(m=13, ks=(5, 3, 2), queries=(9, 7, 5), ood=2, caps=(3, 2, 1), fold_pow=4, query_pow=8)
    for pr in (ref.Params(), ref.Params(**toy2)):
        pf = ref.prove(ref.test_coeffs(pr.m), pr)
        calls.clear()
        assert ref.verify(pf, pr)
        c = count(pr.ks, pr.queries, pr.m, pr.log_blowup, pr.ood, 1, pr.fold_pow, pr.query_pow, 0, pr.caps)
        ok &= same(pr, c, pre_sha=3 + pr.m)                # label, commitment, the point, the claimed value
    pr = ref.Params(m=10, ks=(4, 2), queries=(7, 5), caps=(1, 0), fold_pow=4, query_pow=8, trees=2, batch_pow=4)
    ref.set_ext(pr.ext)
    rng = np.random.default_rng(7)
    polys = [rng.integers(0, ref.P, size=1 << pr.m, dtype=np.uint64) for _ in range(2)]
    trees = [ref.commit(p, pr, 0) for p in polys]

    def start():
        tr = ref.Transcript(pr.label)
        for t in trees:
            tr.absorb(t[0].commitment)
        return tr, [tr.ext() for _ in range(pr.m)]

    tr, r = start()
    claims = []
    for p in polys:
        C = np.zeros((1 << pr.m, ref.EXT), dtype=np.uint64)
        C[:, 0] = p
        claims.append(ref.n_sum(ref.n_mul(ref.n_eval_table(C), ref.n_eq_table(r))))
    pf = ref.Proof(sigma=ref.ZERO, commits=[trees[0][0].commitment], commits0=[trees[1][0].commitment])
    ref.whir_prove(tr, pr, pf, polys, trees, r)
    ref.check_shape(pf, pr)
    tr, r = start()
    calls.clear()
    ref.whir_verify(tr, pr, pf, r, claims)
    ok &= same(pr, count(pr.ks, pr.queries, pr.m, pr.log_blowup, pr.ood, 2, pr.fold_pow, pr.query_pow, pr.batch_pow, pr.caps))
    sys.exit(0 if ok else 1)


def main():
    configs = [(lam, blowup, trees) for lam in (100, 128) for blowup in (2, 3, 4) for trees in (1, 3)]
    with Pool(8) as pool:
        rows = pool.map(big_step, configs)
    print("The last circuit, by the big step it verifies (2^26 cells, no grinding):")
    for r in rows:
        print(f"  {r['lam']} bits, blowup 2^{r['blowup']} ({2 ** (BIG + r['blowup']) * 8 / 2 ** 30:.0f} GiB per tree), "
              f"{r['trees']} tree(s), queries {r['queries']}: {r['perms']:,} permutations, {r['mults']:,} "
              f"multiplications, {r['work'] / 1e6:.2f}M cells of work ({100 * r['hashing'] / r['work']:.0f}% hashing), "
              f"2^{r['log2']:.1f} with layout")
    worst = max(rows, key=lambda r: r["work"])
    print(f"Largest, with degree-3 constraints (180 cells per permutation): "
          f"2^{math.log2((worst['perms'] * PERM[3] + worst['arith']) * LAYOUT):.1f}")
    with Pool(8) as pool:
        jobs = [(h, lam, trees, grind) for h in (20, 21, 22) for lam in (100, 128) for trees in (1, 2) for grind in (20, 28)]
        out = pool.starmap(last_proof, jobs)
    print("The last circuit's proof in Script (blowup 2^8, 128 columns):")
    for (h, lam, trees, grind), w in zip(jobs, out):
        print(f"  2^{h} cells ({2 ** (h + 8) * 8 / 2 ** 30:.0f} GiB per tree), {lam} bits, {trees} tree(s), {grind}-bit grinding: "
              + (f"{w['weight']:,} WU (opening {w['opening']:,}, circuit {w['extras']:,}), varops floor {w['floor']:,} WU, "
                 f"queries {w['queries']}, {w['hashes'] / 1e9:.2f}G hashes of grinding" if w else "infeasible"))


if __name__ == "__main__":
    check() if sys.argv[1:] == ["check"] else main()
