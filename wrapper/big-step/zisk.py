"""ZisK's last stage as an Air, from the fixture the Script verifier's tools extract (zisk/fixtures/circuit.json).

The opening of the quotient is dropped: the zerocheck needs none. The constraint code then ends at the sum of
the constraints, which must be zero on every row.

    python3 -B zisk.py [100 2]     # proves the fixture's proof again at that security and blowup, and verifies it

Needs ZisK's proving key, its build with proofman-dump.patch applied, and the Rust prover (../prover).
"""
from __future__ import annotations

import json
import struct
import sys
from pathlib import Path

import bigstep

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "last-circuit"))
import whir  # noqa: E402

REPO = Path(__file__).resolve().parents[2]
FIXTURE = REPO / "zisk/fixtures/circuit.json"


def air() -> bigstep.Air:
    c = json.loads(FIXTURE.read_text())
    assert c["verkey"] == json.loads(CONST.with_suffix(".verkey.json").read_text()), "the fixture is of another key"
    keep = [i for i, e in enumerate(c["evals"]) if e[0] != 3]          # all but the quotient's pieces
    new = {old: i for i, old in enumerate(keep)}
    def operand(s): return ("eval", new[s[1]]) if s[0] == "eval" else tuple(s)
    code = [(op, dest, operand(a), operand(b)) for op, dest, a, b in c["constraints"]]
    # every row, no values of the air or the proof: nothing but these operands, and ZisK's three challenges
    assert all(s[0] in ("tmp", "eval", "number", "public") or s[0] == "challenge" and s[1] < 3
               for _, _, a, b in code for s in (a, b))
    evals = tuple((t, col, dim, c["opening_points"][pos]) for t, col, dim, pos in (c["evals"][i] for i in keep))
    return bigstep.Air(n=c["n_bits"], widths=tuple(c["widths"][:3]), evals=evals, code=tuple(code),
                       publics=c["publics"], degree=bigstep.degree(code))


# The big step's WHIR parameters: the queries by (security bits, log blowup). At 100 bits the first round has one
# query more than the Johnson bound asks for, which the machine-checked agreement bound needs (SECURITY.md).
KS = (5, 3, 3, 3, 3, 3, 3)
QUERIES = {(100, 2): (103, 34, 26, 21, 17, 15, 13), (100, 3): (69, 29, 23, 19, 16, 14, 12),
           (128, 2): (130, 43, 33, 26, 22, 19, 17), (128, 3): (86, 37, 29, 24, 20, 18, 16)}
KEY = REPO / "build/zisk-key/sha256/provingKey"
CONST = KEY / "zisk/vadcop_final_compressed/vadcop_final_compressed.const"
WRAP = REPO / "build/zisk-build/zisk/target/release/cargo-zisk"
DUMP = Path(__file__).resolve().parent / "dump"
FINAL = REPO / "build/zisk-proofs/fib-final.bin"           # the fixture's proof before ZisK's last stage


def params(lam: int, log_blowup: int) -> whir.Params:
    return whir.Params(25, log_blowup, KS, QUERIES[lam, log_blowup])


def constants_at(a: bigstep.Air, r: list) -> tuple:
    """ZisK's constants (the key's file, a row after the other) as a table's polynomial, at the point r. A proof
    that verifies claims this value for the tree under vk at a point drawn after vk: the tree then commits to
    these constants, which the Rust prover alone says otherwise (fastbig.root)."""
    N, width = 1 << a.n, a.widths[0]
    words = struct.unpack(f"<{N * width}Q", CONST.read_bytes())
    rows, cols, acc = whir.eq_table(r[:a.n]), whir.eq_table(r[a.n:]), (0, 0, 0)
    for col in range(width):
        s = [sum(x * e[t] for x, e in zip(words[col::width], rows)) % bigstep.P for t in range(3)]
        acc = bigstep.e_add(acc, bigstep.e_mul(cols[col], tuple(s)))
    return acc


def wrap(out: Path, force: Path | None = None, final: Path = FINAL) -> float:
    """ZisK's own wrap of the proof `final` up to its stage-2 trace, dumped to `out` by the patch
    proofman-dump.patch (cm1.bin, cm2.bin, publics.bin, challenges2.bin). force: a file with the two stage-2
    challenges to use in place of ZisK's own. Returns the seconds."""
    import os, subprocess, time
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, PIL2_DUMP_DIR=str(out), PIL2_DUMP_EXIT="1", RUSTUP_TOOLCHAIN="1.97-aarch64-apple-darwin",
               PATH=os.environ["PATH"] + ":" + str(Path.home() / ".zisk/bin"))
    if force:
        env["PIL2_FORCE_STAGE2"] = str(force)
    t0 = time.time()
    subprocess.run([str(WRAP), "wrap", "-p", str(final), "-k", str(KEY), "--minimal",
                    "-o", str(out / "out.bin")], check=True, capture_output=True, cwd=out, env=env)
    return time.time() - t0


def prove(lam: int, log_blowup: int, final: Path = FINAL) -> tuple:
    """(air, parameters, program, vk, public values, proof, seconds by step) for a proof before ZisK's last stage."""
    import tempfile, time
    import fastbig
    a, wp = air(), params(lam, log_blowup)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        t0 = time.time()
        vk = fastbig.root(a, wp, CONST, tmp)
        setup = time.time() - t0
        prog = bigstep.program(a, wp, vk)
        first = wrap(DUMP / "a", final=final)
        pub = list(struct.unpack(f"<{a.publics}Q", (DUMP / "a/publics.bin").read_bytes()))
        spent = {}
        def second(alpha, gamma):
            (tmp / "force").write_bytes(struct.pack("<6Q", *alpha, *gamma))
            spent["wrap again"] = wrap(DUMP / "b", tmp / "force", final)
            assert (DUMP / "b/cm1.bin").read_bytes()[:1 << 16] == (DUMP / "a/cm1.bin").read_bytes()[:1 << 16]
            return DUMP / "b/cm2.bin"
        pf, times = fastbig.prove(a, wp, prog, CONST, DUMP / "a/cm1.bin", DUMP / "a/publics.bin", second, tmp)
    times.update(spent, **{"setup: commit constants": setup, "wrap to stage 1": first})
    return a, wp, prog, vk, pub, pf, times


if __name__ == "__main__":
    import time
    lam, blowup = (int(x) for x in sys.argv[1:3]) if len(sys.argv) > 2 else (100, 2)
    a, wp, prog, vk, pub, pf, times = prove(lam, blowup)
    print(f"2^{a.n} rows, widths {a.widths}, {len(a.evals)} values in {len(a.groups())} groups, {len(a.code)} operations, "
          f"degree {a.degree}, {a.publics} public values; tables of 2^{a.m} cells")
    t0 = time.time()
    mc, _ = bigstep.verify(a, wp, prog, vk, pub, pf)
    assert pf.claims[0] == constants_at(a, [mc.get(f"r{l}") for l in range(a.m)])
    print(f"{lam} bits, blowup 2^{blowup}: program {len(prog.rows):,} rows; proof {pf.size():,} bytes verifies, and its "
          f"constants are the key's ({time.time() - t0:.0f} s in Python)")
    print("seconds:", ", ".join(f"{k} {v:.1f}" for k, v in times.items()))
