"""The Rust prover of ../prover (cargo build --release --offline there), driven from Python: the last circuit's
proof (prove_last), and what ../big-step/fastbig.py shares with it. test.py checks that its proof is
argument.prove's, byte for byte.
"""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

import gl
import whir

BIN = Path(__file__).resolve().parent.parent / "prover/target/release/prover"
BUILD = Path(__file__).resolve().parent / "build"


def perm_file() -> Path:
    """The permutation's constants as the prover reads them."""
    BUILD.mkdir(exist_ok=True)
    path = BUILD / "perm.bin"
    path.write_bytes(b"".join(x.to_bytes(8, "little") for x in gl.PERM_WORDS))
    return path


def args(H, pr: whir.Params) -> list:
    out = ["--m", pr.m, "--blowup", pr.log_blowup,
           "--ks", ",".join(map(str, pr.ks)), "--queries", ",".join(map(str, pr.queries)), "--ood", pr.ood,
           "--fold-pow", pr.fold_pow, "--query-pow", ",".join(str(pr.qpow(i)) for i in range(pr.rounds))]
    out += ["--digest", H.digest_bytes] if H.name == "sha256" else ["--perm", perm_file()]
    return [str(x) for x in out]


def proof(H, d: dict, pr: whir.Params = None) -> whir.Proof:
    """A proof from the prover's JSON: its paths as a multiproof where pr asks for one."""
    sha = H.name == "sha256"
    def digest(x): return bytes.fromhex(x) if sha else tuple(x)
    def ext(x): return tuple(x)
    return whir.Proof(
        roots=[digest(r) for r in d["roots"]],
        sumcheck=[[(ext(c0), ext(c2)) for c0, c2 in r] for r in d["sumcheck"]],
        ood=[[ext(e) for e in r] for r in d["ood"]], leaves=d["leaves"],
        paths=[whir.round_paths(pr, i, js, ps) if pr else ps for i, (js, ps) in
               enumerate(zip(d["indices"], [[[digest(x) for x in path] for path in r] for r in d["paths"]]))],
        final_coeffs=[ext(e) for e in d["final_coeffs"]],
        final_sumcheck=[(ext(c0), ext(c2)) for c0, c2 in d["final_sumcheck"]],
        fold_nonces=[[bytes.fromhex(n) for n in r] for r in d["fold_nonces"]], nonces=[bytes.fromhex(n) for n in d["nonces"]],
        more_leaves=d.get("more_leaves", []),
        more_paths=[[[digest(x) for x in path] for path in q] for q in d.get("more_paths", [])])


# ------------------------------------------------------------------ the last circuit's own proof
class Recorder:
    """Field operations on values known only to the prover, recorded as straight-line code for the Rust prover
    (prover/src/zc.rs). A value is ("in", i), ("c", k) or ("t", j); a constant is a tuple of three integers."""

    def __init__(self):
        self.ops, self.memo, self.consts = [], {}, {}

    def const(self, e) -> tuple:
        return ("c", self.consts.setdefault(tuple(e), len(self.consts)))

    def op(self, kind: int, a, b) -> "V":
        key = (kind, a, b)
        if key not in self.memo:
            self.ops.append(key)
            self.memo[key] = V(("t", len(self.ops) - 1))
        return self.memo[key]


class V:
    __slots__ = ("ref",)
    def __init__(self, ref): self.ref = ref
    def __eq__(self, o): return isinstance(o, V) and o.ref == self.ref
    def __hash__(self): return hash(self.ref)


def program(lay) -> tuple:
    """(the code of all constraints as one value, by powers of the challenge; the values it reads). The inputs are
    the opened values of this row and the next (argument.slots), the public columns, and the challenge."""
    import argument, circuit
    R = Recorder()
    def ref(a): return a.ref if isinstance(a, V) else R.const(a)
    def sym(*xs): return any(isinstance(x, V) for x in xs)
    def r_add(a, b): return R.op(0, *sorted((ref(a), ref(b)))) if sym(a, b) else gl.e_add(a, b)
    def r_sub(a, b): return R.op(1, ref(a), ref(b)) if sym(a, b) else gl.e_sub(a, b)
    def r_x(a): return R.op(4, ref(a), ref(a)) if sym(a) else gl.e_x(a)
    def r_scale(c, a):
        c %= gl.P
        return gl.e_scale(c, a) if not sym(a) else gl.ZERO if c == 0 else a if c == 1 else R.op(3, ref(a), R.const(gl.lift(c)))
    def r_mul(a, b):
        if not sym(a, b):
            return gl.e_mul(a, b)
        if isinstance(a, V) and isinstance(b, V):
            return R.op(2, *sorted((ref(a), ref(b))))
        a, b = (a, b) if isinstance(a, V) else (b, a)
        return r_scale(b[0], a) if b[1] == b[2] == 0 else R.op(2, ref(a), ref(b))

    class Sym(circuit.Ext):
        @staticmethod
        def addc(a, c): return r_add(a, gl.lift(c))

    cur, nxt = argument.slots(lay)
    evals = [(0, cols[0], len(cols), off) for group, off in ((cur, 0), (nxt, 1)) for _, cols in group]
    col = 0
    for name in lay.public:
        width = 3 if name in lay.wide or name in lay.consts else 1
        evals.append((1, col, width, 0))
        col += width
    ins = [V(("in", i)) for i in range(len(evals) + 1)]
    fns = dict(e_add=r_add, e_sub=r_sub, e_mul=r_mul, e_scale=r_scale, e_x=r_x)
    saved = [(m, name, getattr(m, name)) for m in (circuit, argument) for name in fns if hasattr(m, name)]
    for m, name, _ in saved:
        setattr(m, name, fns[name])
    try:
        rows = [argument.expand(g, ins[at:at + len(g)], lay.ncols) for g, at in ((cur, 0), (nxt, len(cur)))]
        pub = dict(zip(lay.public, ins[len(cur) + len(nxt):]))
        value = argument.combine(ins[len(evals)], *circuit.constraints(lay, Sym, rows[0], rows[1], pub))
    finally:
        for m, name, f in saved:
            setattr(m, name, f)
    return R, value, evals, cur, nxt


def export(lay, path: Path) -> None:
    """The program file for `prover last`."""
    import argument
    R, value, evals, cur, nxt = program(lay)
    base = len(evals) + 1
    def slot(r): return r[1] if r[0] == "in" else base + r[1] if r[0] == "c" else base + len(R.consts) + r[1]
    out = [[lay.n, lay.ncols, argument.D, len(evals), len(R.consts), len(R.ops), len(cur), len(nxt)]]
    out += [list(e) for e in evals] + [[e for e, _ in cur + nxt]] + [list(c) for c in R.consts]
    out += [[kind, base + len(R.consts) + k, slot(a), slot(b)] for k, (kind, a, b) in enumerate(R.ops)]
    out.append([slot(value.ref), base + len(R.consts) + len(R.ops)])
    path.write_text("\n".join(" ".join(map(str, line)) for line in out) + "\n")


def columns(cols: list) -> bytes:
    """Columns of words, a column after the other."""
    from array import array
    return b"".join(array("Q", c).tobytes() for c in cols)


def prove_last(lay, trace: list, cs, wp: whir.Params, H, tmp: Path) -> tuple:
    """argument.prove by the Rust prover: (proof, seconds by step)."""
    import argument, circuit
    export(lay, tmp / "prog.txt")
    table = circuit.public(lay, cs).table()
    cols = []
    for name in lay.public:
        cols += [[e[t] for e in table[name]] for t in range(3)] if name in lay.wide or name in lay.consts else [table[name]]
    (tmp / "pub.bin").write_bytes(columns(cols))
    (tmp / "trace.bin").write_bytes(columns([list(c) for c in zip(*trace)]))
    tr = H.Transcript()
    tr.absorb(cs.flat(lay))
    subprocess.run([str(BIN), "last", *args(H, wp), "--prog", str(tmp / "prog.txt"), "--trace", str(tmp / "trace.bin"),
                    "--pub", str(tmp / "pub.bin"), "--state", tr.state.hex(), "--out", str(tmp / "last.json")], check=True)
    d = json.loads((tmp / "last.json").read_text())
    return dict(sumcheck=[[tuple(c) for c in msg] for msg in d["sumcheck"]], cells=[tuple(e) for e in d["cells"]],
                next=[tuple(e) for e in d["next"]], opening=proof(H, d["opening"], wp)), d["times"]

