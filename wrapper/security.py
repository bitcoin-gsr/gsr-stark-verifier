#!/usr/bin/env python3
"""The soundness error of the two steps, term by term in bits, for the parameters the code uses. The terms and
the lemmas behind them are SECURITY.md's.

    python3 -I -B security.py            # the tables of SECURITY.md
    python3 -I -B security.py printed    # with the multiplicity as BCHKS25's theorem 4.6 prints it
    python3 -I -B security.py checked    # with the agreement bound that ArkLib has checked in Lean
    python3 -B security.py check         # the counts below against the code's own objects
    python3 -I -B security.py search 100 12 28 35,29,34,35 [default]   # the last proof's fewest queries there

The opening's terms are script-primitives/whir_model.py's; the terms of the two arguments around it are this
file's.
"""
from __future__ import annotations

import itertools
import math
import sys
from collections import defaultdict
from dataclasses import replace
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE / d) for d in ("script-primitives", "big-step", "last-circuit")]
import argument  # noqa: E402
import last_stage  # noqa: E402
import vm  # noqa: E402
import whir  # noqa: E402
import whir_model as wm  # noqa: E402
import zisk  # noqa: E402

FIELD = wm.FIELDS["Goldilocks^3"]
F = FIELD.F                                    # log2 of the challenge field's size: 192
MS = (3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256)   # multiplicities tried; the theorems need at least 3
SETTINGS = [(bits, blowup) for bits in (100, 128) for blowup in (2, 3)]

# What check() compares with the code. The openings' parameters are read from the code directly.
BIG = dict(n=18, degree=8, values=642, groups=111, vc=275,     # vc: the degree in the constraints' challenge
           stage2=30)                          # assumed (A3): log2 of the degree of ZisK's stage-2 argument
CIRCUIT = dict(n=15, vars=22, scalar=111, wide=23,
               theta=164,                         # the largest power of theta in the claim
               rows=11_116, text=2_779, exports=144)
MULTICOLLISION = 4                             # sets of constants with one digest that a prover is granted
POSEIDON = 256                                 # bits of a Poseidon2 digest and of the sponge's capacity


def opening(variables: int, blowup: int, ks: tuple, queries: tuple, trees: int, fold: int, query) -> wm.Whir:
    """The opening with, for each round, the multiplicity that makes its smallest term largest. The multiplicity
    is the analysis's choice of proximity parameter; the verifier does not depend on it. fold, query: grinding bits
    after each folding message and before each round's queries (one number, or each round's)."""
    def score(wh): return sorted(round(v, 6) for k, v in wh.security().items() if k != "total")
    best = wm.Whir(FIELD, variables, blowup, ks, queries, (MS[0],) * len(ks), w=trees, fold_pow=fold,
                   query_pow=query, mu_pow=0, ood_samples=1)
    improved = True
    while improved:
        improved = False
        for i in range(len(ks)):
            for m in MS:
                trial = replace(best, ms=best.ms[:i] + (m,) + best.ms[i + 1:])
                if score(trial) > score(best):
                    best, improved = trial, True
    return best


def lists(wh: wm.Whir) -> float:
    """log2 of the codewords within the first round's proximity parameter: (m + 1/2) / sqrt(rate)."""
    return math.log2(wh.ms[0] + 0.5) + wh.log_blowup / 2


def big_step(bits: int, blowup: int) -> tuple:
    b, p = BIG, zisk.params(bits, blowup)
    wh = opening(p.m, blowup, p.ks, p.queries, 3, 0, 0)
    L, s = lists(wh), wh.security()
    return {
        "ZisK's stage-2 challenges (A3)": F - b["stage2"] - L,
        "zerocheck: point and constraints' challenge": F - math.log2(b["n"] + b["vc"]) - L,
        "zerocheck: a round": F - math.log2(b["degree"] + 1) - L,
        "combining the values": F - math.log2(b["values"] + b["groups"]) - L,
        "batching sumcheck: a round": F - 1 - L,
        "joining the tables: the claims": F - 1 - L,
        "joining the tables: proximity": s["mu_batching"],
        "opening: folding rounds": s["fold_rbr"],
        "opening: out-of-domain samples": s["ood_rbr"],
        "opening: queries": s["shift_rbr"],
        "Poseidon2: trees and sponge": POSEIDON / 2,
    }, wh


def last_proof(bits: int) -> tuple:
    c = CIRCUIT
    blowup, ks, queries, fold, query = last_stage.LAST[bits]                       # as measure.last_params
    wh = opening(c["vars"], blowup, ks, queries, 1, fold, query)
    L, s = lists(wh), wh.security()
    powers = c["wide"] + -(-c["scalar"] // 3)      # argument.combine: the scalar constraints go in threes
    return {
        "zerocheck: point and constraints' challenge": F - math.log2(c["n"] + powers) - L,
        "zerocheck: a round": F - math.log2(argument.D + 1) - L,
        "combining the values": F - math.log2(c["theta"]) - L,
        "opening: folding rounds": s["fold_rbr"],
        "opening: out-of-domain samples": s["ood_rbr"],
        "opening: queries": s["shift_rbr"],
        "SHA-256: collisions of the digest": 8 * last_stage.DIGEST[bits] / 2,
    }, wh


def size(wh, digest: int) -> int:
    """The model's bytes of the last proof's opening as the Script takes it: each round's paths below its top
    levels, one multiproof over those (whir.top_levels), and 5-byte nonces."""
    pb, paths = wm.proof_bytes(wh, digest, True), 0
    for rd in wh.rounds()[0]:
        top = whir.top_levels(rd["depth"], rd["q"])
        paths += (rd["q"] * (rd["depth"] - top) + wm.siblings_expected(top, rd["q"])) * digest
    return round(pb["total"] - pb["paths"] + paths - pb["pow"] * (8 - whir.NONCE) / 8)


def smallest(bits: int, blowup: int, fold: int, query) -> tuple:
    """(folding, queries, the model's bytes) of the last proof's smallest opening whose terms all reach `bits` at
    this blowup and grinding. Each folding the model's search offers starts three queries a round below its own
    count, and the query that raises the smallest term most is added until every term reaches `bits`."""
    v, digest, best = CIRCUIT["vars"], last_stage.DIGEST[bits], None
    for k0, k in itertools.product((4, 5), (3, 4, 5)):      # the Script folds 2^5 values at most
        d = wm.design(FIELD, v, blowup, k0, k, bits, fold_pow=fold, query_pow=min(query) if isinstance(query, tuple) else query)
        if d is None or isinstance(query, tuple) and len(query) != len(d.ks):
            continue
        qs = [max(1, q - 3) for q in d.queries]
        wh = opening(v, blowup, d.ks, tuple(qs), 1, fold, query)
        while wh.security()["total"] < bits and sum(qs) < 300:
            trials = [opening(v, blowup, d.ks, tuple(qs[:j] + [qs[j] + 1] + qs[j + 1:]), 1, fold, query) for j in range(len(qs))]
            j = max(range(len(qs)), key=lambda j: (trials[j].security()["total"], -size(trials[j], digest)))
            qs[j], wh = qs[j] + 1, trials[j]
        b = size(wh, digest)
        if wh.security()["total"] >= bits and (best is None or b < best[2]):
            best = (d.ks, tuple(qs), b)
    return best


def in_circuit() -> dict:
    """Challenges that the last circuit's trace draws from the big step's own Poseidon2 transcript (lemma 7)."""
    c = CIRCUIT
    fractions = 3 * c["rows"] + 4 * c["text"]
    return {"kappa: the constants": F - math.log2(MULTICOLLISION * c["exports"]),
            "lam: the lookups": F - math.log2(4 * fractions + 2 * vm.CELLS + 18),
            "gam: the lookups": F - math.log2(2 * fractions)}


def table(title: str, terms: dict) -> float:
    print(f"\n{title}")
    for name, bits in terms.items():
        print(f"  {bits:7.1f}  {name}")
    return min(terms.values())


def degree_in(code, challenge: int) -> int:
    deg = {}
    def of(s): return deg[s[1]] if s[0] == "tmp" else int(tuple(s) == ("challenge", challenge))
    for op, dest, a, b in code:
        deg[dest] = of(a) + of(b) if op == "mul" else max(of(a), of(b))
    return deg[code[-1][1]]


def degree(lay) -> int:
    """The largest degree of the last circuit's constraints in the cells of two rows and the public columns: on a
    random line through them, the constant columns fixed, every constraint is a polynomial in t, and finite
    differences give its degree."""
    import random, circuit
    P, rng = 2 ** 64 - 2 ** 32 + 1, random.Random(0)
    def line(): return [tuple(rng.randrange(P) for _ in range(3)) for _ in range(2)]
    cells, pubs = [line() for _ in range(2 * lay.ncols)], {}
    def at(t):
        def pt(l): return tuple((a + b * t) % P for a, b in zip(*l))
        class Pub(dict):
            def __missing__(self, k): return pubs.setdefault(k, line())[0] if k in lay.consts else pt(pubs.setdefault(k, line()))
        s, w = circuit.constraints(lay, circuit.Ext, [pt(l) for l in cells[:lay.ncols]], [pt(l) for l in cells[lay.ncols:]], Pub())
        return [v for _, v in s + w]
    vals = [at(t) for t in range(argument.D + 3)]
    def nonzero(k): return any(sum((-1) ** i * math.comb(k, i) * vals[i][j][e] for i in range(k + 1)) % P
                               for j in range(len(vals[0])) for e in range(3))
    return next(k for k in range(argument.D + 2) if not nonzero(k + 1))


def check():
    """The counts above against the code. Nothing is proved: the last circuit's layout follows from the big
    step's parameters and program. The program holds the constants' commitment, as immediates that share no row
    with its other constants: four large values stand for it."""
    import bigstep, circuit, measure
    vk = tuple(2 ** 63 + t for t in range(4))
    a = zisk.air()
    assert (a.n, a.degree, len(a.evals), len(a.groups()), degree_in(a.code, 2)) == \
        (BIG["n"], BIG["degree"], BIG["values"], BIG["groups"], BIG["vc"])
    for case in SETTINGS:
        wp = zisk.params(*case)
        assert (wp.ood, wp.fold_pow, wp.query_pow) == (1, 0, 0) and case in measure.REAL
        lay = circuit.Layout(wp, bigstep.program(a, wp, vk))
        assert (lay.n, lay.n + circuit.clog2(lay.ncols)) == (CIRCUIT["n"], CIRCUIT["vars"])
        lp, sha = measure.last_params(CIRCUIT["vars"], case[0])         # the last proof as measure.py proves it
        assert (lp.log_blowup, lp.ks, lp.queries, lp.fold_pow, lp.query_pow) == last_stage.LAST[case[0]] \
            and lp.ood == 1 and lp.multi and sha.digest_bytes == last_stage.DIGEST[case[0]]
        assert len(bigstep.exports(a, wp)) == CIRCUIT["exports"] and (lay.nV, lay.nT) == (CIRCUIT["rows"], CIRCUIT["text"])
        row, pub = [(1, 0, 0)] * lay.ncols, defaultdict(lambda: (1, 0, 0))
        scalar, wide = circuit.constraints(lay, circuit.Ext, row, row, pub)
        this, following = argument.slots(lay)
        width = 1 << circuit.clog2(lay.ncols)
        assert (len(scalar), len(wide)) == (CIRCUIT["scalar"], CIRCUIT["wide"])
        assert max(max(e for e, _ in this), width + max(e for e, _ in following)) == CIRCUIT["theta"]
    assert degree(lay) == argument.D
    print("the counts are the code's")


def as_printed():
    """Theorem 4.6 as printed: a multiplicity m allows the proximity parameter 1 - sqrt(rate) (1 + 1/m) only
    (SECURITY.md, Sources)."""
    wm.agreement = lambda r, m: min(1.0, 2.0 ** (-r / 2) * (1 + 1 / m))


def as_checked():
    """ArkLib's thm:mca_rs_johnson in place of BCHKS25's theorem 4.6: (words - 1) n^2 (m + 1/2)^7 /
    (3 rate^(3/2) |F|) at the same proximity parameter."""
    model = wm.prox_gap
    def prox_gap(F, d, r, batch, m):
        bits, size = model(F, d, r, batch, m)
        if m is None or batch <= 1:
            return bits, size
        return F - (math.log2(batch - 1) + 2 * (d + r) + 7 * math.log2(m + 0.5) - math.log2(3) + 1.5 * r), size
    wm.prox_gap = prox_gap


if __name__ == "__main__":
    mode = sys.argv[1:]
    if mode[:1] == ["search"] and len(mode) in (5, 6):
        if mode[5:] != ["default"]:                # BCHKS25's bound with "default", else the checked one
            as_checked()
        print(smallest(*map(int, mode[1:4]), tuple(map(int, mode[4].split(","))) if "," in mode[4] else int(mode[4])))
        sys.exit()
    if mode not in ([], ["printed"], ["checked"], ["check"]):
        raise SystemExit(__doc__)
    if mode == ["check"]:
        check()
        sys.exit()
    {"printed": as_printed, "checked": as_checked}.get("".join(mode), lambda: None)()
    low = {}
    for bits, blowup in SETTINGS:
        terms, wh = big_step(bits, blowup)
        low[f"big step at 2^{blowup}", bits] = table(
            f"Big step, {bits} bits, blowup 2^{blowup}: multiplicities {wh.ms}, list 2^{lists(wh):.1f}", terms)
    for bits in (100, 128):
        terms, wh = last_proof(bits)
        low["last proof", bits] = table(f"Last proof, {bits} bits: multiplicities {wh.ms}, list 2^{lists(wh):.1f}", terms)
    inside = table("In the last circuit, any setting", in_circuit())
    print("\nThe smallest term")
    for (name, bits), v in low.items():
        print(f"  {min(v, inside):7.1f}  {bits} bits, {name}")
