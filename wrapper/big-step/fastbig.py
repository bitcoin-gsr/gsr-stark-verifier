"""The Rust prover (wrapper/prover) for the big step: its proofs are bigstep.prove's, and bigstep.verify checks them.

    python3 -B fastbig.py            # the small system: the same proof as bigstep.prove
"""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path

import bigstep
import vm

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "last-circuit"))
import fast as whir_fast  # noqa: E402
import whir  # noqa: E402
from gl import P  # noqa: E402

BIN = Path(__file__).resolve().parent.parent / "prover/target/release/prover"


def export(air: bigstep.Air, wp: whir.Params, prog: vm.Program, path: Path) -> None:
    """The constraint system and the verifier's program as numbers: prover/src/bigstep.rs's load."""
    N, ne = 1 << air.n, len(air.evals)
    numbers = sorted({s[1] % P for op in air.code for s in op[2:] if s[0] == "number"})
    first = ne + 3 + air.publics + len(numbers)
    tmp = {op[1]: first + i for i, op in enumerate(air.code)}
    def slot(s):
        kind, i = s
        return {"eval": lambda: i, "challenge": lambda: ne + i, "public": lambda: ne + 3 + i,
                "number": lambda: ne + 3 + air.publics + numbers.index(i % P), "tmp": lambda: tmp[i]}[kind]()
    groups = air.groups()
    given = {name: i for i, name in enumerate([f"sum{i}" for i in range(wp.rounds - 1)] + ["weight", "x", "bind"])}
    out = [[air.n, air.c, air.degree, air.publics, ne, len(numbers), len(air.code), len(groups), wp.rounds, len(prog.rows)]]
    out += [[t, col, dim, o % N] for t, col, dim, o in air.evals] + [numbers]
    out += [[("add", "sub", "mul").index(op), tmp[dest], slot(a), slot(b)] for op, dest, a, b in air.code]
    out += [[tmp[air.code[-1][1]]]] + [[t, o % N, len(ids)] + ids for t, o, ids in groups]
    for r in prog.rows:
        feed = (0, 0) if r.feed is None else (1, r.feed[1]) if r.feed[0] == "public" else (2, given[r.feed[1]])
        out.append([3 if r.op == vm.IMM else r.op, r.src or 0, int(r.setb), r.word, *feed])
    out.append([prog.names[f"seed{i}"] for i in range(wp.rounds)])
    out.append([prog.names[name] for name in bigstep.ZEROS])
    path.write_text("\n".join(" ".join(map(str, line)) for line in out) + "\n")


def rows(table: list, path: Path) -> None:
    """A table (columns) as a file of rows."""
    path.write_bytes(b"".join(x.to_bytes(8, "little") for row in zip(*table) for x in row))


def proof(d: dict) -> bigstep.Proof:
    ext = lambda e: tuple(e)
    return bigstep.Proof(roots=[tuple(r) for r in d["roots"]], zerocheck=[[ext(c) for c in msg] for msg in d["zerocheck"]],
                         evals=[ext(e) for e in d["evals"]], batching=[(ext(a), ext(b)) for a, b in d["batching"]],
                         claims=[ext(e) for e in d["claims"]], opening=whir_fast.proof(bigstep.H, d["opening"]))


def run_args(wp, tmp: Path, const: Path) -> list:
    return [str(BIN), "bigstep", *whir_fast.args(bigstep.H, wp), "--air", str(tmp / "air.txt"), "--const", str(const)]


def root(air: bigstep.Air, wp: whir.Params, const: Path, tmp: Path) -> tuple:
    """The commitment to the constants: the verifying key."""
    export(air, wp, bigstep.program(air, wp, (0, 0, 0, 0)), tmp / "air.txt")
    out = subprocess.run(run_args(wp, tmp, const) + ["--root-only", "1"],
                         check=True, capture_output=True, text=True).stdout.split()
    assert out[0] == "root", out
    return tuple(map(int, out[1:]))


def prove(air: bigstep.Air, wp: whir.Params, prog: vm.Program, const: Path, cm1: Path, publics: Path, stage2, tmp: Path) -> tuple:
    """(proof, seconds by step). stage2(alpha, gamma): the path of the stage-2 table's file."""
    export(air, wp, prog, tmp / "air.txt")
    args = run_args(wp, tmp, const) + ["--cm1", str(cm1), "--publics", str(publics), "--out", str(tmp / "proof.json")]
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as p:
        line = p.stdout.readline().split()
        assert line and line[0] == "challenges", line
        ch = list(map(int, line[1:]))
        p.stdin.write(f"{stage2(tuple(ch[:3]), tuple(ch[3:]))}\n")
        p.stdin.flush()
        done = p.stdout.readline()
        assert done.startswith("done"), done
    d = json.loads((tmp / "proof.json").read_text())
    return proof(d), d["times"]


if __name__ == "__main__":
    air, wp, prog, vk, consts, committed, stage1, stage2, pub = bigstep.small_case()
    want = bigstep.prove(air, wp, prog, consts, committed, stage1, stage2, pub)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        rows(consts, tmp / "const"), rows(stage1, tmp / "cm1")
        (tmp / "publics").write_bytes(b"".join(x.to_bytes(8, "little") for x in pub))
        def second(alpha, gamma):
            rows(stage2(alpha, gamma), tmp / "cm2")
            return tmp / "cm2"
        got, times = prove(air, wp, prog, tmp / "const", tmp / "cm1", tmp / "publics", second, tmp)
    assert got == want, [k for k in vars(want) if getattr(got, k) != getattr(want, k)]
    bigstep.verify(air, wp, prog, vk, pub, got)
    print(f"the small system: the Rust prover's proof is bigstep.prove's ({got.size():,} bytes) and verifies")
