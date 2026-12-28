#!/usr/bin/env python3
"""Varops floor of the opening of a binary-field WHIR proof in the recursion.fast entry's shape (47 openings at 128
bits), priced with the kernels measured by kernels.py. Estimates: the operation counts are not from a built verifier.

    python3 -I -B estimate.py     # needs results.json from kernels.py
"""
import json
from pathlib import Path

K = {r["kernel"]: r["varops"] for r in json.loads((Path(__file__).parent / "results.json").read_text())}
WIDE = K["GF(2^128) multiply, spread form"]
NARROW_LOW = K["64-bit by 128-bit multiply, spread form, reduced mod the 128-bit polynomial"]
NARROW_HIGH = 2 * K["GF(2^64) multiply, spread form"]          # GF(2^128) as a tower over GF(2^64)
SPREAD = K["packed to spread form, 4 word(s) at once, per 64-bit word"]
CLMUL = K["GF(2^128) multiply, packed, with OP_CLMUL priced as OP_MUL (stand-in: MUL in its place)"]
REGISTER = 4_152     # one field-register multiply as bip-unknown-ring-register.md prices a base-field one (assumed)
MERKLE_LEVEL = 8_870  # gsr-script-wrap whir_model: SHA-256 of 64 B plus the level's stack work (estimated there)
GLUE = 1.4            # gsr-script-wrap: kernel-to-verifier factor measured on its WHIR verifiers

# low: counted from the shape (22 rows folded 6 times, 25 rows folded 4 times, a 260-coefficient final polynomial
# at 9 points); high: the count of an unpublished note on BEEP (section 7b). Words: opened 64-bit words.
CASES = {"low": dict(narrow=700, wide=3_400, words=1_372, hashes=1_100, narrow_cost=NARROW_LOW),
         "high": dict(narrow=3_500, wide=5_000, words=2_208, hashes=1_100, narrow_cost=NARROW_HIGH)}


def floor_wu(varops: float) -> int:
    return round((varops + 500_000) / 10_000)


for name, c in CASES.items():
    hashing = c["hashes"] * MERKLE_LEVEL
    today = c["narrow"] * c["narrow_cost"] + c["wide"] * WIDE + c["words"] * SPREAD + hashing
    clmul = (c["narrow"] + c["wide"]) * CLMUL + hashing
    register = (c["narrow"] + c["wide"]) * REGISTER + hashing
    print(f"{name:4s}  today {GLUE * today / 1e6:6.0f}M varops, floor {floor_wu(GLUE * today):7,d} WU | "
          f"OP_CLMUL {GLUE * clmul / 1e6:5.0f}M, {floor_wu(GLUE * clmul):6,d} WU | "
          f"field register {GLUE * register / 1e6:4.0f}M, {floor_wu(GLUE * register):5,d} WU")
