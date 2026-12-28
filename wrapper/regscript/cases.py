"""The proofs the RegScript verifier is run on: the last circuit's, made with a transcript that absorbs at most
CHUNK words in one hash. RegScript's HASH takes 1,024 bytes, and the verifier in ../last-circuit absorbs the
constants, the opened values and the final polynomial each in one longer hash; nothing else differs."""
from __future__ import annotations

import os
import pickle
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "last-circuit"))
sys.setrecursionlimit(100_000)

import whir

CHUNK = 60                                    # words: 480 bytes, what a register holds
whir.CHUNK = CHUNK
os.environ["ABSORB_CHUNK"] = str(CHUNK)       # the Rust prover's

import argument
import circuit
import fast
import measure
from circuit import Layout, clog2

BUILD = HERE / "build"


def small() -> tuple:
    """The big step's small system: (layout, constants, last proof, parameters, hash, {name: (constants, proof)}
    of invalid ones), kept in build/. The parameters have the real ones' shape: a first round that folds 32 to
    one, a final polynomial of 64 coefficients, multiproofs, and grinding that differs by round."""
    path = BUILD / f"small-{CHUNK}.pkl"
    if not path.exists():
        lay, cs, trace, _, _, (bad_cs, bad_trace) = measure.small_case()
        wp = whir.Params(m=lay.n + clog2(lay.ncols), log_blowup=1, ks=(5, 4, 4), queries=(6, 5, 4), fold_pow=4,
                         query_pow=(6, 5, 7), multi=True)
        H = whir.Sha(26)
        with tempfile.TemporaryDirectory() as tmp:
            proof = fast.prove_last(lay, trace, cs, wp, H, Path(tmp))[0]
            wrong = fast.prove_last(lay, bad_trace, bad_cs, wp, H, Path(tmp))[0]
        assert proof == argument.prove(lay, trace, cs, wp, H) and argument.verify(lay, cs, proof, wp, H)
        bad = invalid(lay, cs, proof, wp)
        bad["the trace of an invalid big-step proof"] = (bad_cs, wrong)
        for cheat, fails in whir.ALONE.items():              # proofs that fail one check of the opening and no other
            bad[f"a prover's {cheat}, failing only the {fails}"] = (cs, argument.prove(lay, trace, cs, wp, H, cheat=cheat))
        for name, (cs2, pf) in bad.items():
            try:
                argument.verify(lay, cs2, pf, wp, H)
            except whir.Reject:
                continue
            raise AssertionError(name)
        BUILD.mkdir(exist_ok=True)
        path.write_bytes(pickle.dumps((lay, cs, proof, wp, H, bad)))
    return pickle.loads(path.read_bytes())


def invalid(lay, cs, proof: dict, wp) -> dict:
    """A valid proof with one part changed, each way ../last-circuit's tests do: {name: (constants, proof)}."""
    bad = {name: (cs2, pf) for name, cs2, pf in argument.invalid(lay, cs, proof)}
    for name, change in whir.mutations(wp).items():
        bad[f"the opening's {name}"] = (cs, {**proof, "opening": whir.mutated(proof["opening"], change)})
    return bad


def real(lam: int = 100) -> tuple:
    """ZisK's proof through the big step (measure.big_step's, from its cache) and the last proof of it by the
    Rust prover, kept in build/: (layout, constants, proof, parameters, hash)."""
    path = BUILD / f"last-{lam}-{CHUNK}.pkl"
    if not path.exists():
        air, pr, prog, vk, publics, pf, _ = measure.big_step((lam, 2))
        lay = Layout(pr, prog)
        wp, H = measure.last_params(lay.n + clog2(lay.ncols), lam)
        cs, trace = circuit.traced(lay, air, publics, pf)[:2]
        with tempfile.TemporaryDirectory() as tmp:
            proof, times = fast.prove_last(lay, trace, cs, wp, H, Path(tmp))
        assert argument.verify(lay, cs, proof, wp, H)
        BUILD.mkdir(exist_ok=True)
        path.write_bytes(pickle.dumps((lay, cs, proof, wp, H, times)))
    return pickle.loads(path.read_bytes())[:5]


if __name__ == "__main__":
    lay, cs, proof, wp, H = real(int(sys.argv[1]) if len(sys.argv) > 1 else 100)
    print("proved and verified:", wp)
