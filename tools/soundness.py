#!/usr/bin/env python3
"""Soundness of the recursion-circuit STARK under RISC Zero's parameters and under this repository's.

A port of RISC Zero v3.0.6's calculator (risc0/zkp/src/prove/soundness.rs) with the FRI queries, the rate and the
proof-of-work bits as arguments, where the calculator has constants. It sums the errors of the permutation
argument, of FRI with its batching of all trace and check columns, and of DEEP-ALI, under three assumptions:

    proven          FRI in the list-decoding regime (up to 1 - sqrt(rate)), with the Johnson parameter m >= 3
                    that gives the most bits (RISC Zero fixes m = 16)
    proximity gaps  Conjecture 8.4 of Proximity Gaps (ePrint 2020/654) and Conjecture 2.3 of DEEP-FRI, eta = 0.05
    toy problem     ethSTARK's conjecture: every query counts for log2(1/rate) bits

The proof of work divides the query-phase error by 2^bits and nothing else. The hash is not part of the model:
26-byte digests have 104 bits of collision resistance.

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


def bits(queries: int, log_inv_rate: int, pow_bits: int) -> dict[str, float]:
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

    def total(theta: float, gap: float, l_plus: float, m: float) -> float:
        commit = (n_trace + pieces - 0.5) * gap + (2 * m + 1) * (domain + 1) * FOLD * rounds / (rho ** 0.5 * FIELD)
        query = (1 - theta) ** queries / 2.0 ** pow_bits
        deep = l_plus * (pieces * (trace + combo - 1) + trace - 1) / (FIELD - trace - domain)
        ali = l_plus * n_trace / FIELD
        return -math.log2(plonk + commit + query + deep + ali)

    def proven(m: int) -> float:
        alpha = (1 + 1 / (2 * m)) * rho ** 0.5
        gap = (m + 0.5) ** 7 / (3 * rho ** 1.5) * domain ** 2 / FIELD
        m_plus = math.ceil(1 / (combo * (alpha / rho_plus ** 0.5 - 1)))
        return total(1 - alpha, gap, (m_plus + 0.5) / rho_plus ** 0.5, m)

    theta = 1 - rho - ETA
    gaps = total(theta, n_trace * domain / (ETA * rho * FIELD), domain / (1 - rho_plus - theta), 16)
    toy = -math.log2(plonk + 1 / FIELD + rho ** queries / 2.0 ** pow_bits)
    return {"proven": max(proven(m) for m in range(3, 100)), "proximity gaps": gaps, "toy problem": toy}


if __name__ == "__main__":
    for name, params in (("RISC Zero v3.0.6", (50, 2, 0)),
                         ("this repository", (ref.QUERIES, ref.LOG_INV_RATE, ref.POW_BITS))):
        print(f"{name:17} queries {params[0]:2}, rate 1/{1 << params[1]:<2}, proof of work {params[2]:2} bits: "
              + ", ".join(f"{k} {v:.1f}" for k, v in bits(*params).items()))
