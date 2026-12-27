#!/usr/bin/env python3
"""Varops of field-multiplication kernels in Tapleaf 0xC2 Script, measured with Core's evalscript (BIP 440 prices of
the pinned gsr node). Every kernel's result is checked against a Python reference, except the OP_CLMUL stand-in.

    python3 -I -B kernels.py      # writes results.json next to this file
"""
import importlib.util
import json
import random
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]  # assembler, node wrapper, Goldilocks kernels
sys.path[:0] = [str(REPO / "verifier"), str(REPO / "tools")]
from script import assemble, num  # noqa: E402
import node  # noqa: E402


def load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


gl = load("goldilocks", REPO / "zisk/verifier/goldilocks.py")
pk = load("zpacked", REPO / "zisk/verifier/packed.py")
P = gl.P
BUDGET = 10**10


def flat(ops: list) -> list:
    """Inline the macros of zisk/verifier/packed.py: (name, body) and (count, body)."""
    out = []
    for o in ops:
        if isinstance(o, tuple):
            out += flat(o[1]) * (o[0] if isinstance(o[0], int) else 1)
        else:
            out.append(o)
    return out


def run(ops: list, witness: list[bytes]) -> tuple[int, int]:
    s = bytes(assemble(ops).code)
    r = node.evalscript(s, witness, BUDGET)
    assert r["ok"], r["error"]
    return r["varops"], len(s)


def cost(body: list, witness: list[bytes], expected: int | None) -> tuple[int, int]:
    """Varops and bytes of `body` (witness -- result), less a script that drops the inputs and does the same check."""
    if expected is None:
        full, _ = run(body + ["DROP", 1], witness)
        base, _ = run(["DROP"] * len(witness) + [1], witness)
    else:
        full, _ = run(body + [expected, "NUMEQUAL"], witness)
        base, _ = run(["DROP"] * len(witness) + [expected, expected, "NUMEQUAL"], witness)
    return full - base, len(bytes(assemble(body).code))


# ---- binary fields: one coefficient per byte, so OP_MUL multiplies without carries ----
def clmul(a: int, b: int) -> int:
    r = 0
    while b:
        if b & 1:
            r ^= a
        a, b = a << 1, b >> 1
    return r


def gf2_reduce(x: int, n: int, taps: tuple) -> int:
    for i in range(x.bit_length() - 1, n - 1, -1):
        if x >> i & 1:
            x ^= (1 << i) | (1 << (i - n)) | sum(1 << (i - n + t) for t in taps)
    return x


def spread(x: int, nbits: int) -> int:
    return sum(((x >> i) & 1) << (8 * i) for i in range(nbits))


def ones(k: int) -> int:
    return int.from_bytes(b"\1" * k, "little")


def gf2_mul_ops(n: int, taps: tuple) -> list:
    """(a b -- a * b) in GF(2)[X]/(X^n + X^taps + 1), spread form. A byte of the product counts the pairs, at most n,
    so it never carries; AND with 0x01 bytes keeps the parity. Two folds through the polynomial, then parity again."""
    c = 1 + sum(1 << (8 * t) for t in taps)
    fold = ["DUP", n, "LEFT", "SWAP", 8 * n, "RSHIFT", c, "MUL", "ADD"]
    return ["MUL", ones(2 * n - 1), "AND", *fold, *fold, ones(n), "AND"]


def spread_ops(nbits: int) -> list:
    """(packed nbits-bit value -- spread form): halving moves with periodic masks, log2(nbits) stages."""
    ops, k = [], nbits // 2
    while k >= 1:
        low = sum(((1 << k) - 1) << (16 * k * g) for g in range(nbits // (2 * k)))
        ops += ["DUP", low, "AND", "SWAP", low << k, "AND", 7 * k, "LSHIFT", "OR"]
        k //= 2
    return ops


def main() -> None:
    rng = random.Random(1)
    rows = []

    def add(name: str, varops: int, size: int, note: str = "") -> None:
        rows.append({"kernel": name, "varops": varops, "script_bytes": size, "note": note})

    for n, taps in ((64, (4, 3, 1)), (128, (7, 2, 1))):
        a, b = rng.getrandbits(n), rng.getrandbits(n)
        add(f"GF(2^{n}) multiply, spread form", *cost(gf2_mul_ops(n, taps), [num(spread(a, n)), num(spread(b, n))],
                                                     spread(gf2_reduce(clmul(a, b), n, taps), n)))
    a, b = rng.getrandbits(64), rng.getrandbits(128)
    add("64-bit by 128-bit multiply, spread form, reduced mod the 128-bit polynomial",
        *cost(gf2_mul_ops(128, (7, 2, 1)), [num(spread(a, 64)), num(spread(b, 128))],
              spread(gf2_reduce(clmul(a, b), 128, (7, 2, 1)), 128)))
    for words in (1, 4):
        x = rng.getrandbits(64 * words) | 1 << (64 * words - 1)
        v, size = cost(spread_ops(64 * words), [num(x)], spread(x, 64 * words))
        add(f"packed to spread form, {words} word(s) at once, per 64-bit word", v // words, size)
    a, b = rng.getrandbits(128) | 1 << 127, rng.getrandbits(128) | 1 << 127
    red = ["DUP", 16, "LEFT", "SWAP", 128, "RSHIFT", 0x87, "MUL", "XOR"]
    add("GF(2^128) multiply, packed, with OP_CLMUL priced as OP_MUL (stand-in: MUL in its place)",
        *cost(["MUL", *red, *red], [num(a), num(b)], None), "hypothetical opcode")

    x, y = [rng.randrange(P) for _ in range(3)], [rng.randrange(P) for _ in range(3)]
    add("Goldilocks^3 multiply (zisk/verifier/packed.py), canonical result",
        *cost(flat([pk.EXT_MUL, pk.CANON]), [num(pk.pack(x)), num(pk.pack(y))], pk.pack(list(gl.mul(tuple(x), tuple(y))))))
    add("Goldilocks multiply, OP_MUL then OP_MOD", *cost(["MUL", P, "MOD"], [num(x[0]), num(y[0])], x[0] * y[0] % P))
    for k in (8, 64, 128):
        a, b = rng.getrandbits(8 * k) | 1 << (8 * k - 1), rng.getrandbits(8 * k) | 1 << (8 * k - 1)
        add(f"OP_MUL, {k} B by {k} B", *cost(["MUL"], [num(a), num(b)], a * b))

    (Path(__file__).parent / "results.json").write_text(json.dumps(rows, indent=1))
    for r in rows:
        print(f"{r['kernel']:94s} {r['varops']:8,d} varops {r['script_bytes']:5d} B")


if __name__ == "__main__":
    main()
