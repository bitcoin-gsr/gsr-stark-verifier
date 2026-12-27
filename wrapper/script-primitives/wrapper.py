#!/usr/bin/env python3
"""How big a circuit verifying ZisK's last proof is, and what its own proof would weigh in Script.

    python3 -I -B wrapper.py KEY     # KEY: the stock provingKey/zisk folder of ZisK v1.5.0-alpha

Part 1 reads ZisK's key: the cells of each recursion circuit and the BLAKE3 compressions in the proof it verifies.
Part 2 prices WHIR openings with whir_model.py. It leaves out what the circuit itself adds:
sumcheck messages, column values and the constraint script. Both parts are estimates; see
wrapper/RESULTS.md.
"""
import itertools
import json
import math
import sys
from dataclasses import replace
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import whir_model as wm  # noqa: E402


def blake3_compressions(nbytes: int) -> int:
    """64-byte blocks, plus one parent compression per extra 1 KiB chunk."""
    return max(1, math.ceil(nbytes / 64)) + max(0, math.ceil(nbytes / 1024) - 1)


def verify_cost(si: dict) -> int:
    """BLAKE3 compressions to check one FRI proof: rows and paths of every tree, then the fold trees."""
    s, w = si["starkStruct"], si["mapSectionsN"]
    cap, doms, folds = s["lastLevelVerification"], s["logDomainSizes"], s["foldingFactors"]
    trees = [w[k] for k in ("const", "cm1", "cm2", "cm3")]
    per_query = sum(blake3_compressions(8 * x) for x in trees) + len(trees) * (doms[0] - cap)
    per_query += sum(blake3_compressions(24 << f) + d - cap for f, d in zip(folds[1:], doms[1:-1]))
    return per_query * s["numQueries"]


def cells(si: dict) -> int:
    return sum(si["mapSectionsN"].values()) << si["starkStruct"]["nBits"]


key = Path(sys.argv[1])
load = lambda p: json.loads((key / p).read_text())  # noqa: E731
for outer, inner in (("vadcop_final_compressed/vadcop_final_compressed", "vadcop_final/vadcop_final"),
                     ("vadcop_final/vadcop_final", "Zisk/recursive2/recursive2")):
    c, n = cells(load(outer + ".starkinfo.json")), verify_cost(load(inner + ".starkinfo.json"))
    print(f"{outer.split('/')[0]}: {c / 1e6:.1f}M cells (2^{math.log2(c):.1f}) verify {n:,} BLAKE3 compressions, "
          f"{c / n:,.0f} cells each")

FIELD, SCRIPT = wm.FIELDS["Goldilocks^3"], 6_800  # bytes of a measured WHIR verifier script


def opening(h: int, blowup: int, trees: int, lam: int, digest: int):
    """Script weight of one WHIR opening of `trees` polynomials of 2^h Goldilocks elements each, or None."""
    best = None
    for k0, k in itertools.product((2, 3, 4, 5), (3, 4, 5)):
        d = wm.design(FIELD, h, blowup, k0, k, lam, query_pow=28, fold_pow=28, w=trees)
        if d is not None:
            proof = wm.proof_bytes(replace(d, w=1), digest, trees0=trees)["total"]
            best = min(best or proof, proof)
    return best and best + SCRIPT + wm.TX_OVERHEAD


# h = 26: one wrapper verifying ZisK's proof directly. h = 20..23: a small second stage verifying the first one's.
for h, blowup in ((26, 5), (26, 8), (23, 7), (22, 8), (20, 8)):
    for lam, digest in ((100, 26), (128, 32)):
        w = [opening(h, blowup, t, lam, digest) for t in (1, 2, 3)]
        print(f"2^{h} cells per tree, blowup 2^{blowup} ({2 ** (h + blowup) * 8 / 2 ** 30:.0f} GiB per tree), {lam} proven "
              f"bits: " + ", ".join(f"{t} tree(s) {x:,} WU" if x else f"{t} tree(s) infeasible" for t, x in enumerate(w, 1)))
