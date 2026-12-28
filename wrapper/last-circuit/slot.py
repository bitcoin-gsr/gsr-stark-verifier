"""The verifier as a side system's verifier for gsr-bridge (its docs/INTERFACE.md, "The verifier slot"): macro
declarations, then a main part that finds SHA-256(pi) above the proof items, pi being the program's public output.

    python3 -B slot.py

1. ZisK's real proof against the SHA-256 of its own output (36 bytes), alone and spliced as the settle leaf does.
2. The bridge's settle leaf built around the verifier for a 32-byte output: the weight of an empty settlement of
   the rollup, and where the leaf stops on this proof, which proves another program.

Needs what measure.py needs, and for 2 the gsr-rollup checkout with its gsr-bridge submodule and node builds.
"""
import hashlib
import sys
from pathlib import Path

import measure
import scriptgen
from circuit import Consts
from scriptgen import KEY, OUT

ROLLUP = Path(__file__).resolve().parents[3] / "gsr-rollup/rollup"       # a checkout of gsr-rollup beside this repository
CASE = measure.REAL[0]


def output(cs: Consts, nbytes: int) -> bytes:
    return b"".join((w & 0xffffffff).to_bytes(4, "little") for w in cs.publics[KEY:KEY + nbytes // 4])


def alone(nbytes: int = 36) -> None:
    sys.path.insert(0, str(ROLLUP.parent / "gsr-bridge"))
    from gsrlib.script_builder import split_decls, push_bytes
    lay, wp, H, cs, proof, _ = measure.last_step(CASE)
    out, slot = output(cs, nbytes), (cs.publics[:KEY], nbytes)
    script, summary = measure.build(lay, wp, H, True, slot)

    def items(cs2, jd): return measure.stack(summary, {**scriptgen.witness(lay, cs2, proof, wp, slot=slot), "jd": jd})
    wit = items(cs, hashlib.sha256(out).digest())
    r = measure.run(script, wit)
    assert r["ok"], r["error"]
    tx = measure.spend(script, wit, r["varops"])
    print(f"slot verifier, {CASE[0]} bits: script {len(script):,} B, spend {tx['weight']:,} WU, {r['varops']:,} varops "
          f"of {tx['budget']:,}: ZisK's proof accepted for jd = SHA-256(its output)")

    def public(i, v):
        flat = cs.flat(lay)
        return Consts.unflat(lay, flat[:i] + [v] + flat[i + 1:])
    other = public(KEY, cs.publics[KEY] + 1)
    bad = {"another jd": (cs, hashlib.sha256(out + b"x").digest()),
           "another output word, with its own jd": (other, hashlib.sha256(output(other, nbytes)).digest())}
    for name, (cs2, jd) in bad.items():
        assert not measure.run(script, items(cs2, jd))["ok"], name
    # what the script supplies itself, the witness cannot say otherwise: the key, the zero words, 4-byte words
    unsaid = (("another program key", 0, cs.publics[0] + 1), ("an output word above 32 bits", KEY + 1, 1 << 32),
              ("a nonzero word after the output", KEY + nbytes // 4, 1), ("a nonzero last output word", KEY + OUT - 1, 1))
    for name, i, v in unsaid:
        try:
            scriptgen.witness(lay, public(i, v), proof, wp, slot=slot)
        except AssertionError:
            continue
        raise AssertionError(name)
    # as covenants.build_settle splices it: the verifier's declarations, the leaf's own work, the verifier's main
    bodies, vmain = split_decls(script)
    decls, tail = script[:len(script) - len(vmain)], bytes([0xa8, 0x6b, 0x6c]) + vmain      # SHA256, to and from the altstack
    assert bodies and not split_decls(vmain)[0]
    assert measure.run(decls + push_bytes(out) + tail, wit[:-1])["ok"]
    assert not measure.run(decls + push_bytes(out[:-1] + bytes([out[-1] ^ 1])) + tail, wit[:-1])["ok"]
    print(f"  refused: {', '.join(bad)}; not expressible: {', '.join(n for n, _, _ in unsaid)}; spliced behind a leaf "
          f"that computes jd ({len(bodies)} declarations first): accepted, and refused for another output")


def settlement() -> None:
    sys.path.insert(0, str(ROLLUP))
    import paths  # noqa: F401
    import covenants
    import ledger
    import transactions
    from gsrlib import measure_tx, sha

    def empty(vscript, items):                       # as gsr-rollup's zkproof/verifier.py measures it
        covenants.use_side_system(ledger.REQ_LEN, vscript)
        w = transactions.Wallet("zk measure")
        for k in range(3):
            w.coins.append(transactions.Utxo(sha(b"zk measure %d" % k).hex(), 0, 5_000_000, bytes(w.spk)))
        b = transactions.Bridge(3, 4)
        t0 = ledger.AccountTree(8)
        t0.set(0, covenants.key("zk measure creator")[1], 10_000, 0)
        b.genesis(w, t0.root()[0], t0.total(), ledger.leaves_blob(t0), height=100)
        _, tr = ledger.run_program(b.bid, t0, b.head.utxo.value, 0, ledger.Batch(beneficiary=covenants.key("zk op")[1]))
        S, spent, _ = b.settle_tx(tr, [], [], w, height=101, proof=items)
        return S, measure_tx(S, spent)
    try:
        S, run = empty(None, None)
        print(f"the rollup's empty settlement with the stand-in: {S.get_weight():,} WU, {run['varops']:,} varops")
        for case in measure.REAL[::2]:
            lay, wp, H, cs, proof, _ = measure.last_step(case)
            for nbytes in (36, 32):                  # the proof's output is 36 bytes; cut to 32 for the bridge's form
                slot, flat = (cs.publics[:KEY], nbytes), cs.flat(lay)
                cut = Consts.unflat(lay, [0 if KEY + nbytes // 4 <= i < KEY + OUT else w for i, w in enumerate(flat)])
                vscript, summary = measure.build(lay, wp, H, True, slot)
                items = measure.stack(summary, {**scriptgen.witness(lay, cut, proof, wp, slot=slot), "jd": b""})[:-1]
                S, run = empty(vscript, items)
                assert run.get("error") == "EQUALVERIFY", run        # the output is not pi
            print(f"  with the verifier at {case[0]} bits: {S.get_weight():,} WU, funding {run['budget']:,} varops. The "
                  "leaf runs to the comparison of the proof's output with pi and stops there")
    finally:
        covenants.use_side_system(ledger.REQ_LEN)


if __name__ == "__main__":
    sys.setrecursionlimit(100_000)
    alone()
    settlement()
