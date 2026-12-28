"""The RegScript verifier on the small system's last proof and on that proof with one part changed:

    REGSCRIPT=<a checkout of github.com/JeremyRubin/regscript> python3 test.py

With `real` (and ../README.md's ZisK proof and prover): the same on the 100-bit last proof, and its sizes.
"""
from __future__ import annotations

import random
import sys
from dataclasses import replace

import cases
import gen
import rs
import whir
from asm import Program
from register_vm import ScriptFailure

LIMIT = 16_000_000          # ticks: the most a block allows
FLIPS = 60


def load(lay, wp, H, budget: int = None) -> tuple:
    text, info = gen.build(lay, wp, H, budget=budget)
    program, lines = rs.assemble(text, True)
    return text, program, lines, info


def run(loaded: tuple, stream: bytes, ticks: int = LIMIT) -> tuple:
    """(the receipt, None), or (None, where the program refused the stream and why)."""
    text, program, lines, _ = loaded
    try:
        return rs.run(program, stream, ticks), None
    except ScriptFailure as e:
        at, src = rs.where(e)[0], text.split("\n")
        k = lines[at] - 1 if at is not None else 0
        while k > 0 and "#" not in src[k]:
            k -= 1
        return None, f"{src[k].split('#')[1].strip()}: {e}"


def check(lay, cs, proof, wp, H, bad: dict) -> tuple:
    loaded = load(lay, wp, H)
    receipt, why = run(loaded, gen.stream(lay, cs, proof, wp))
    assert receipt, why
    refused = {}
    for name, (cs2, pf) in bad.items():
        got, refused[name] = run(loaded, gen.stream(lay, cs2, pf, wp))
        assert not got, name
    return loaded, receipt, refused


def multiproof(rounds: int = 300) -> None:
    """The multiproof's routines against whir.multi_ok, on trees small enough that indices repeat and meet."""
    rng, H, depth, Q = random.Random(1), whir.Sha(25), 4, 5
    pg = Program()
    pg.region("V", "EMPTY u192", 4)
    pg.region("M", f"EMPTY u{8 * (8 + H.digest_bytes)}", Q + 1)
    gen.tree(pg, H.digest_bytes, Q)
    pg.main += [f"REPEAT(0..={Q - 1}) {{ READ r0 {8 + H.digest_bytes}; CALL &mins {gen.C} }}",
                f"REPEAT(0..={depth - 1}) {{ CALL &mlv {gen.C} }}", f"READ r7 {H.digest_bytes}; CALL &mroot {gen.C}"]
    program = rs.assemble(pg.source())
    seen = [0, 0, 0]
    for _ in range(rounds):
        leaves = [rng.randbytes(H.digest_bytes) for _ in range(1 << depth)]
        levels = [leaves]
        while len(levels[-1]) > 1:
            levels.append([H.node(a, b) for a, b in zip(levels[-1][::2], levels[-1][1::2])])
        js = [rng.randrange(1 << depth) for _ in range(Q)]
        digests = whir.multi_open(js, [[levels[lv][(j >> lv) ^ 1] for lv in range(depth)] for j in js], depth)
        nodes, root = [leaves[j] for j in js], levels[-1][0]
        seen[0] += len(set(js)) < Q
        for kind in range(4):
            ds, ns = list(digests), list(nodes)
            if kind == 1 and ds:
                ds.pop(rng.randrange(len(ds)))
            elif kind == 2:
                ds.insert(rng.randrange(len(ds) + 1), rng.randbytes(H.digest_bytes))
            elif kind == 3:
                ns[rng.randrange(Q)] = rng.randbytes(H.digest_bytes)
            want = whir.multi_ok(H, js, ns, ds, root, depth)
            stream = b"".join(j.to_bytes(8, "big") + h for j, h in zip(js, ns)) + b"".join(ds) + root
            try:
                rs.run(program, stream, LIMIT)
                got = True
            except ScriptFailure:
                got = False
            assert got == want, (js, kind)
            seen[1 + want] += 1
    print(f"multiproof: {seen[2]} accepted and {seen[1]} rejected as whir.multi_ok does, {seen[0]} of {rounds} index sets "
          f"with a repeat")


def small() -> None:
    lay, cs, proof, wp, H, bad = cases.small()
    loaded, receipt, refused = check(lay, cs, proof, wp, H, bad)
    program = loaded[1]
    stream, rng = gen.stream(lay, cs, proof, wp), random.Random(2)
    for at in rng.sample(range(8 * len(stream)), FLIPS):     # the stream with one bit changed, anywhere
        flipped = bytearray(stream)
        flipped[at // 8] ^= 1 << at % 8
        assert not run(loaded, bytes(flipped))[0], at
    assert not run(loaded, stream + b"\0")[0] and not run(loaded, stream[:-1])[0]
    more = [replace(wp, fold_pow=wp.fold_pow + 14)] + [
        replace(wp, query_pow=tuple(b + 14 * (r == i) for r, b in enumerate(wp.query_pow))) for i in range(wp.rounds)]
    for harder in more:                                      # a program that asks for more work than was done
        assert not run(load(lay, harder, H), stream)[0], harder
    print(f"small system (2^{lay.n} rows, {lay.ncols} columns, opening {wp.ks} with {wp.queries} queries): program "
          f"{len(program):,} B, stream {len(stream):,} B, {receipt.budget_spent:,} ticks: accepted")
    print(f"  rejected: the stream a byte longer, a byte shorter, and with one bit changed at each of {FLIPS} places;\n"
          f"  the proof by a program that asks 14 bits more of any of its {len(more)} proofs of work")
    print(f"  {len(refused)} changed proofs rejected: " + "; ".join(f"{k} ({v})" for k, v in refused.items()))


def real(lam: int = 100) -> None:
    lay, cs, proof, wp, H = cases.real(lam)
    (text, program, _, info), receipt, refused = check(lay, cs, proof, wp, H, cases.invalid(lay, cs, proof, wp))
    stream = gen.stream(lay, cs, proof, wp)
    cu = -(-receipt.budget_spent // 4)
    loaded = load(lay, wp, H, cu + 16)                       # the same program with its compute stated
    tx = rs.spend(loaded[1])
    final = rs.run(loaded[1], stream)                        # on the balance the program's header gives
    assert final.budget_spent <= 4 * (cu + 16)
    wit = rs.witness(loaded[1], stream, tx)
    weight = 3 * len(tx.serialize()) + len(tx.serialize(wit))
    print(f"{lam} bits: program {len(loaded[1]):,} B, stream {len(stream):,} B, spend {weight:,} WU; "
          f"{final.budget_spent:,} ticks, a budget of {cu + 16:,} CU ({(cu + 16) / 40_000:.1f}% of a block's)")
    print(f"  the default budget, 164 + {len(wit):,} CU, is {4 * (164 + len(wit)):,} ticks")
    print(f"  holds: {info}")
    print(f"  {len(refused)} changed proofs rejected: " + "; ".join(f"{k} ({v})" for k, v in refused.items()))


if __name__ == "__main__":
    if sys.argv[1:2] == ["real"]:
        real(int(sys.argv[2]) if len(sys.argv) > 2 else 100)
    else:
        multiproof()
        small()
