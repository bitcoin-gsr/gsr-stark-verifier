"""The valid receipt passes; tampered receipts are rejected by both the Python reference and the Script.

Each Script case runs under `bitcoin-util evalscript` with the exact varops budget of its spend (10,000 x weight -
500,000), as consensus would. The cases run against the plain generated script and, when `tools/run.py` has
produced it, against the compressed script in build/verifier.json.

    python3 -m unittest discover -s tests -v
"""
import copy
import hashlib
import json
import struct
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "verifier"), str(ROOT / "tools")]

import generate as g  # noqa: E402
import node  # noqa: E402
import reference as ref  # noqa: E402
from babybear import P  # noqa: E402

RECEIPT = json.loads((ROOT / "fixtures/receipt.json").read_text())
SEAL = (ROOT / "fixtures/seal.bin").read_bytes()
GEN = g.Gen(g.Statement(RECEIPT), ref.load_circuit())
HINTS = g.prover_hints(GEN, RECEIPT, SEAL)
WITNESS = g.build_witness(GEN, RECEIPT, SEAL, HINTS)

# Seal word offsets of the canonical layout (witness.split_seal).
LAYOUT = GEN.layout
W_CODE_TOP = 33
W_COEFF = W_CODE_TOP + 4 * 8 * g.TRACE_TOP
W_FRI_TOP = W_COEFF + LAYOUT.coeff_words
W_FINAL = W_FRI_TOP + 3 * 8 * 32
W_QUERY0 = W_FINAL + 4 * 64
QUERY_WORDS = sum(LAYOUT.rows.values()) + 4 * 8 * g.TRACE_LEVELS + 3 * 64 + 8 * sum(g.FRI_LEVELS)
W_LAST = W_QUERY0 + ref.QUERIES * QUERY_WORDS - 1


def flip(word: int, value=lambda x: x ^ 1) -> bytes:
    """The seal with one 32-bit word changed (default: its low bit flipped)."""
    b = bytearray(SEAL)
    struct.pack_into("<I", b, 4 * word, value(struct.unpack_from("<I", b, 4 * word)[0]))
    return bytes(b)


def noncanonical_word(start: int) -> int:
    """A word at or after `start` that can be re-encoded as itself + P without overflowing 32 bits."""
    return next(w for w in range(start, start + 64) if struct.unpack_from("<I", SEAL, 4 * w)[0] < (1 << 32) - P)


SEAL_CASES = {
    "output globals": flip(5),
    "po2": flip(32),
    "code commitment": flip(W_CODE_TOP + 3),
    "out-of-domain coefficients": flip(W_COEFF + 100),
    "FRI commitment": flip(W_FRI_TOP + 7),
    "final polynomial": flip(W_FINAL + 11),
    "query 0 trace row": flip(W_QUERY0 + LAYOUT.rows["accum"] // 2),
    "query 0 Merkle path": flip(W_QUERY0 + sum(LAYOUT.rows.values())),
    "last query FRI path": flip(W_LAST),
    "noncanonical field word": flip(noncanonical_word(W_QUERY0), lambda x: x + P),
}


def load_scripts() -> dict[str, bytes]:
    scripts = {"plain": bytes(g.generate_script(RECEIPT)[0].code)}
    compressed = ROOT / "build/verifier.json"
    if compressed.exists():
        bundle = json.loads(compressed.read_text())
        if bundle["plain_sha256"] == hashlib.sha256(scripts["plain"]).hexdigest():
            scripts["compressed"] = bytes.fromhex(bundle["script"])
    return scripts


SCRIPTS = load_scripts()


def run(script: bytes, witness: list[bytes], budget_delta: int = 0) -> dict:
    budget = node.spend(script, witness)["varops_budget"] + budget_delta
    return node.evalscript(script, witness, budget)


def reference_accepts(receipt: dict, seal: bytes) -> bool:
    try:
        ref.verify_receipt(receipt, seal)
        return True
    except ref.VerifyError:
        return False


class Valid(unittest.TestCase):
    def test_reference_accepts(self):
        self.assertTrue(reference_accepts(RECEIPT, SEAL))

    def test_script_accepts_with_exact_budget(self):
        for name, script in SCRIPTS.items():
            with self.subTest(script=name):
                r = run(script, WITNESS)
                self.assertTrue(r["ok"], r["error"])
                # The spend's own budget is enough, and the script uses well under it; with a budget one varop
                # below what it uses, it fails.
                short = node.evalscript(script, WITNESS, r["varops"] - 1)
                self.assertFalse(short["ok"])


class Tampered(unittest.TestCase):
    def assert_rejected(self, receipt: dict, seal: bytes, witness: list[bytes], scripts: dict[str, bytes]) -> None:
        self.assertFalse(reference_accepts(receipt, seal), "reference accepted")
        for name, script in scripts.items():
            r = run(script, witness)
            self.assertFalse(r["ok"], f"{name} script accepted")

    def test_tampered_seal(self):
        # The honest DEEP hints are kept, so the Script sees exactly the tampered seal.
        for case, seal in SEAL_CASES.items():
            with self.subTest(case=case):
                self.assert_rejected(RECEIPT, seal, g.build_witness(GEN, RECEIPT, seal, HINTS), SCRIPTS)

    def test_other_statement(self):
        # A receipt for a different claim (other journal) or another control root: the reference is given the
        # changed receipt; the Script for the changed statement is given the honest witness.
        for case, changes in {"claim digest": {"claim_digest": "44" * 32},
                              "control root": {"control_root": "22" * 32}}.items():
            with self.subTest(case=case):
                receipt = {**copy.deepcopy(RECEIPT), **changes}
                script = bytes(g.generate_script(receipt)[0].code)
                self.assert_rejected(receipt, SEAL, WITNESS, {"plain": script})

    def test_tampered_hint(self):
        # DEEP quotient hints are untrusted prover input outside the seal; a wrong one must not pass.
        index = len(WITNESS) - len(g.SETUP_ITEMS) - 1 - g.QUERY_ITEMS.index("hints")  # query 0's hints
        hint = bytearray(WITNESS[index])
        hint[0] ^= 1
        witness = WITNESS[:index] + [bytes(hint)] + WITNESS[index + 1:]
        for name, script in SCRIPTS.items():
            with self.subTest(script=name):
                self.assertFalse(run(script, witness)["ok"])

    def test_witness_shape(self):
        for case, witness in {"missing item": WITNESS[1:], "extra item": [b"\x00"] + WITNESS,
                              "truncated item": [WITNESS[0][:-4]] + WITNESS[1:]}.items():
            for name, script in SCRIPTS.items():
                with self.subTest(case=case, script=name):
                    self.assertFalse(run(script, witness)["ok"])


if __name__ == "__main__":
    unittest.main()
