#!/usr/bin/env python3
"""The soundness error of the two steps, term by term in bits, for the parameters the code uses. The terms and
the lemmas behind them are SECURITY.md's.

    python3 -I -B security.py            # the tables of SECURITY.md
    python3 -I -B security.py printed    # with the multiplicity as BCHKS25's theorem 4.6 prints it
    python3 -I -B security.py checked    # with the agreement bound that ArkLib has checked in Lean
    python3 -B security.py check         # the counts below against the code's own objects (needs the builds)

The opening's terms are script-primitives/whir_model.py's; the terms of the two arguments around it are this
file's.
"""
from __future__ import annotations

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
import whir_model as wm  # noqa: E402
import zisk  # noqa: E402

FIELD = wm.FIELDS["Goldilocks^3"]
F = FIELD.F                                    # log2 of the challenge field's size: 192
MS = (3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256)   # multiplicities tried; the theorems need at least 3
SETTINGS = [(bits, blowup) for bits in (100, 128) for blowup in (2, 3)]

# What check() compares with the code. The openings' parameters are read from the code directly.
BIG = dict(n=18, degree=8, values=642, groups=111, vc=275,     # vc: the degree in the constraints' challenge
           stage2=30)                          # assumed (A3): log2 of the degree of ZisK's stage-2 argument
LAST = dict(n=15, vars=22, blowup=8, grind=20, digest={100: 26, 128: 32}, scalar=111, wide=23,
            theta=164,                         # the largest power of theta in the claim
            rows=11_116, text=2_779, exports=144)
MULTICOLLISION = 4                             # sets of constants with one digest that a prover is granted
POSEIDON = 256                                 # bits of a Poseidon2 digest and of the sponge's capacity


def opening(variables: int, blowup: int, ks: tuple, queries: tuple, trees: int, grind: int) -> wm.Whir:
    """The opening with, for each round, the multiplicity that makes its smallest term largest. The multiplicity
    is the analysis's choice of proximity parameter; the verifier does not depend on it."""
    def score(wh): return sorted(round(v, 6) for k, v in wh.security().items() if k != "total")
    best = wm.Whir(FIELD, variables, blowup, ks, queries, (MS[0],) * len(ks), w=trees, fold_pow=grind,
                   query_pow=grind, mu_pow=0, ood_samples=1)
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
    wh = opening(p.m, blowup, p.ks, p.queries, 3, 0)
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
    c = LAST
    d = last_stage.last_design(c["vars"], bits, 1, c["grind"], c["blowup"])[1]     # as measure.last_params
    wh = opening(c["vars"], c["blowup"], d.ks, d.queries, 1, c["grind"])
    L, s = lists(wh), wh.security()
    powers = c["wide"] + -(-c["scalar"] // 3)      # argument.combine: the scalar constraints go in threes
    return {
        "zerocheck: point and constraints' challenge": F - math.log2(c["n"] + powers) - L,
        "zerocheck: a round": F - math.log2(argument.D + 1) - L,
        "combining the values": F - math.log2(c["theta"]) - L,
        "opening: folding rounds": s["fold_rbr"],
        "opening: out-of-domain samples": s["ood_rbr"],
        "opening: queries": s["shift_rbr"],
        "SHA-256: collisions of the digest": 8 * c["digest"][bits] / 2,
    }, wh


def in_circuit() -> dict:
    """Challenges that the last circuit's trace draws from the big step's own Poseidon2 transcript (lemma 7)."""
    c = LAST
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


def check():
    """The counts above against the code."""
    import bigstep, circuit, measure
    a = zisk.air()
    assert (a.n, a.degree, len(a.evals), len(a.groups()), degree_in(a.code, 2)) == \
        (BIG["n"], BIG["degree"], BIG["values"], BIG["groups"], BIG["vc"])
    for case in SETTINGS:
        wp = zisk.params(*case)
        assert (wp.ood, wp.fold_pow, wp.query_pow) == (1, 0, 0) and case in measure.REAL
        lay, lp, sha, _, proof, _ = measure.last_step(case)
        assert (lay.n, lp.m, lp.log_blowup, lp.ood, lp.fold_pow, lp.query_pow, sha.digest_bytes) == \
            (LAST["n"], LAST["vars"], LAST["blowup"], 1, LAST["grind"], LAST["grind"], LAST["digest"][case[0]])
        assert len(bigstep.exports(a, wp)) == LAST["exports"] and (lay.nV, lay.nT) == (LAST["rows"], LAST["text"])
        row, pub = [(1, 0, 0)] * lay.ncols, defaultdict(lambda: (1, 0, 0))
        scalar, wide = circuit.constraints(lay, circuit.Ext, row, row, pub)
        this, following = argument.slots(lay)
        width = 1 << circuit.clog2(lay.ncols)
        assert (len(scalar), len(wide)) == (LAST["scalar"], LAST["wide"])
        assert max(max(e for e, _ in this), width + max(e for e, _ in following)) == LAST["theta"]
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
