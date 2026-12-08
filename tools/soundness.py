#!/usr/bin/env python3
"""Soundness of the recursion-circuit STARK under RISC Zero's parameters and under this repository's.

A port of RISC Zero v3.0.6's calculator (risc0/zkp/src/prove/soundness.rs) with the FRI queries, the rate and the
proof-of-work bits as arguments, where the calculator has constants. It sums the errors of the permutation
argument, of FRI with its batching of all trace and check columns, and of DEEP-ALI, under four assumptions:

    proven          FRI in the list-decoding regime (up to 1 - sqrt(rate)) with the Johnson parameter m >= 3 that
                    gives the most bits, and correlated agreement for curves as Theorem 4.2 of "On Proximity Gaps
                    for Reed-Solomon Codes" (ECCC TR25-169, ePrint 2025/2055) prints it: linear in the domain size
    proven 2020     the same with the bound of Proximity Gaps (ePrint 2020/654), quadratic in the domain size,
                    which is what RISC Zero's calculator has (with m fixed at 16)
    proximity gaps  Conjecture 8.4 of Proximity Gaps and Conjecture 2.3 of DEEP-FRI, eta = 0.05
    toy problem     ethSTARK's conjecture: every query counts for log2(1/rate) bits

Both proven figures charge every FRI challenge its own round, where RISC Zero's calculator has one term for
them all: the batching challenge a curve of degree one less than the number of batched columns over the whole
domain, and each folding challenge a curve of degree 15 over the folded domain plus the calculator's term for the
weights. That sum is put together here, not quoted from a paper (see the README). A proof of work of b bits before
a challenge divides the error of that challenge's round by 2^b (ePrint 2024/1161, section 3.2). The hash is not
part of the model: 26-byte digests have 104 bits of collision resistance.

    python3 tools/soundness.py
"""
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verifier"))

import reference as ref  # noqa: E402
from witness import PO2  # noqa: E402

FIELD = float(ref.P) ** 4
FOLD, MIN_DEGREE, MAX_DEGREE, ETA = ref.FRI_FOLD, ref.FRI_MIN_DEGREE, 5, 0.05


def bits(queries: int, log_inv_rate: int, pow_bits: dict[str, int]) -> dict[str, float]:
    taps = ref.TapSet(json.loads((ROOT / "fixtures/circuit.json").read_text()))
    w_accum = taps.group_size(ref.GROUP_ACCUM)
    n_trace = w_accum + taps.group_size(ref.GROUP_CODE) + taps.group_size(ref.GROUP_DATA)
    combo = max(len(taps.combo(i)) for i in range(taps.combos_count))
    pieces = MAX_DEGREE - 1
    rho, trace = 2.0 ** -log_inv_rate, 2.0 ** PO2
    domain = trace / rho
    rounds = math.ceil(math.log(trace / MIN_DEGREE, FOLD))
    plonk = w_accum / 4 * (MAX_DEGREE - 2) * trace / FIELD
    rho_plus = (trace + combo) / domain
    work = {k: 2.0 ** v for k, v in pow_bits.items()}

    def weights(m: float) -> float:
        return (2 * m + 1) * (domain + 1) * FOLD * rounds / (rho ** 0.5 * FIELD)

    def total(theta: float, batch: float, fold: float, l_plus: float) -> float:
        query = (1 - theta) ** queries
        deep = l_plus * (pieces * (trace + combo - 1) + trace - 1) / (FIELD - trace - domain)
        ali = l_plus * n_trace / FIELD
        return -math.log2(plonk + batch / work["batch"] + fold / work["fold"] + query / work["query"]
                          + deep / work["deep"] + ali)

    def proven(m: int, linear: bool) -> float:
        alpha = (1 + 1 / (m if linear else 2 * m)) * rho ** 0.5

        def curve(degree: int, n: float) -> float:
            """The chance that a curve of this degree through words on a domain of n points is closer to the code
            than its words are jointly."""
            if linear:
                per = (2 * (m + 0.5) ** 5 + 3 * (m + 0.5) * (1 - alpha) * rho) / (3 * rho ** 1.5) * n
                return degree * (per + (m + 0.5) / rho ** 0.5) / FIELD
            return degree * (m + 0.5) ** 7 / (3 * rho ** 1.5) * n ** 2 / FIELD

        batch = curve(taps.reg_count + ref.CHECK_SIZE - 1, domain)
        fold = weights(m) + sum(curve(FOLD - 1, domain / FOLD ** r) for r in range(1, rounds + 1))
        m_plus = math.ceil(1 / (combo * (alpha / rho_plus ** 0.5 - 1)))
        return total(1 - alpha, batch, fold, (m_plus + 0.5) / rho_plus ** 0.5)

    theta = 1 - rho - ETA
    gaps = total(theta, (n_trace + pieces - 0.5) * n_trace * domain / (ETA * rho * FIELD), weights(16),
                 domain / (1 - rho_plus - theta))
    toy = -math.log2(plonk + 1 / FIELD + rho ** queries / work["query"])
    return {"proven": max(proven(m, True) for m in range(3, 1000)),
            "proven 2020": max(proven(m, False) for m in range(3, 1000)), "proximity gaps": gaps, "toy problem": toy}


if __name__ == "__main__":
    for name, params in (("RISC Zero v3.0.6", (50, 2, dict.fromkeys(ref.POW_BITS, 0))),
                         ("this repository", (ref.QUERIES, ref.LOG_INV_RATE, ref.POW_BITS))):
        print(f"{name:17} queries {params[0]:2}, rate 1/{1 << params[1]:<3}, proof of work "
              + "/".join(str(v) for v in params[2].values()) + " bits: "
              + ", ".join(f"{k} {v:.1f}" for k, v in bits(*params).items()))
