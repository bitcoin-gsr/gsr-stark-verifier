"""The valid receipt passes; each tampered receipt is rejected, and by the check it targets.

Every Script run uses `bitcoin-util evalscript` with the exact varops budget of its spend (10,000 x weight -
500,000), as consensus would. Each case names one of the verifier's checks (generate.CHECKS). The verifier must
reject it, and so must the verifier with every other check disabled (its VERIFY replaced by DROP), with a VERIFY
failing: the named check rejects the case on its own. The full verifier runs as the plain generated script and,
when `tools/run.py` has produced it, as the compressed script in build/verifier.json.

    python3 -m unittest discover -s tests -v
"""
import copy
import functools
import hashlib
import json
import re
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
HINTS = g.prover_hints(RECEIPT, SEAL)
WITNESS = g.build_witness(GEN, RECEIPT, SEAL, HINTS)
VERIFY_FAILED = re.compile(r"Script failed an OP_(NUM)?(EQUAL)?VERIFY operation")

# Seal word offsets of the canonical layout (witness.split_seal); the seal opens with the 33 output globals.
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


def setup_index(name: str) -> int:
    return len(WITNESS) - 1 - g.SETUP_ITEMS.index(name)


def replaced(index: int, item: bytes) -> list[bytes]:
    return WITNESS[:index] + [item] + WITNESS[index + 1:]


def flipped_byte(item: bytes) -> bytes:
    return bytes([item[0] ^ 1]) + item[1:]


def with_proof(**changes) -> dict:
    receipt = copy.deepcopy(RECEIPT)
    receipt["control_inclusion_proof"].update(changes)
    return receipt


QUERY0_HINTS = len(WITNESS) - len(g.SETUP_ITEMS) - 1 - g.QUERY_ITEMS.index("hints")
OTHER_DIGEST = ["11" * 32] + RECEIPT["control_inclusion_proof"]["digests"][1:]

# A changed seal: (seal, check). The reference verifier must reject it too.
SEAL_CASES = {
    "po2": (flip(32), "po2"),
    "inner control root in the output globals": (flip(2), "outputs"),
    "claim digest in the output globals": (flip(g.CLAIM_OUT + 3), "outputs"),
    "code commitment": (flip(W_CODE_TOP + 3), "code root"),
    "out-of-domain coefficients": (flip(W_COEFF + 100), "constraint"),
    "FRI commitment": (flip(W_FRI_TOP + 7), "merkle"),
    "final polynomial": (flip(W_FINAL + 11), "final"),
    "query 0 trace row": (flip(W_QUERY0 + LAYOUT.rows["accum"] // 2), "merkle"),
    "query 0 Merkle path": (flip(W_QUERY0 + sum(LAYOUT.rows.values())), "merkle"),
    "last query FRI path": (flip(W_LAST), "merkle"),
    "noncanonical field word": (flip(noncanonical_word(W_QUERY0), lambda x: x + P), "range"),
}
# A receipt for another statement: (changes, check). The Script is generated for the changed statement and given
# the honest witness; the reference verifier is given the changed receipt.
STATEMENT_CASES = {
    "claim digest": ({"claim_digest": "44" * 32}, "outputs"),
    "inner control root": ({"inner_control_root": "11" * 32}, "outputs"),
    "control root": ({"control_root": "22" * 32}, "control path"),
}
# A changed control-ID inclusion proof in the receipt: (receipt, check). Both verifiers get the changed receipt.
PROOF_CASES = {
    "control path digest": (with_proof(digests=OTHER_DIGEST), "control path"),
    "control index": (with_proof(index=1), "control path"),
}
# A changed witness that is not part of the receipt: (witness, check).
WITNESS_CASES = {
    "DEEP hint": (replaced(QUERY0_HINTS, flipped_byte(WITNESS[QUERY0_HINTS])), "deep"),
    "DEEP hint, against the FRI layer check": (replaced(QUERY0_HINTS, flipped_byte(WITNESS[QUERY0_HINTS])), "fri"),
    "control index 256": (replaced(setup_index("ctrl_index"), b"\x00\x01"), "size"),
    "zero-padded control index": (replaced(setup_index("ctrl_index"), WITNESS[setup_index("ctrl_index")] + b"\x00"),
                                  "size"),
    "truncated item": (replaced(setup_index("out"), WITNESS[setup_index("out")][:-4]), "size"),
}
# No case targets z4 (z^4 outside the base field): no change to the proof moves the out-of-domain point into it.
UNTARGETED = {"z4"}


def load_scripts() -> dict[str, bytes]:
    scripts = {"plain": g.generate_script(RECEIPT)}
    compressed = ROOT / "build/verifier.json"
    if compressed.exists():
        bundle = json.loads(compressed.read_text())
        if bundle["plain_sha256"] == hashlib.sha256(scripts["plain"]).hexdigest():
            scripts["compressed"] = bytes.fromhex(bundle["script"])
    return scripts


SCRIPTS = load_scripts()


@functools.cache
def only(check: str, statement: str = "{}") -> bytes:
    """The plain verifier (for RECEIPT with `statement` changes) with every check but `check` disabled."""
    receipt = {**RECEIPT, **json.loads(statement)}
    return g.generate_script(receipt, frozenset(g.CHECKS) - {check})


def run(script: bytes, witness: list[bytes], budget: int | None = None) -> dict:
    return node.evalscript(script, witness, node.spend(script, witness)["varops_budget"] if budget is None else budget)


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
                # The spend's own budget is enough; a budget one varop below what the script uses is not.
                self.assertFalse(run(script, WITNESS, r["varops"] - 1)["ok"])


class Tampered(unittest.TestCase):
    def assert_rejected_by(self, check: str, witness: list[bytes], scripts: dict[str, bytes],
                           statement: dict | None = None) -> None:
        for name, script in scripts.items():
            self.assertFalse(run(script, witness)["ok"], f"{name} script accepted")
        r = run(only(check, json.dumps(statement or {}, sort_keys=True)), witness)
        self.assertFalse(r["ok"], f"the {check} check alone accepted")
        self.assertRegex(r["error"], VERIFY_FAILED)

    def test_tampered_seal(self):
        # The honest DEEP hints are kept, so the Script sees exactly the tampered seal.
        for case, (seal, check) in SEAL_CASES.items():
            with self.subTest(case=case, check=check):
                self.assertFalse(reference_accepts(RECEIPT, seal), "reference accepted")
                self.assert_rejected_by(check, g.build_witness(GEN, RECEIPT, seal, HINTS), SCRIPTS)

    def test_other_statement(self):
        for case, (changes, check) in STATEMENT_CASES.items():
            with self.subTest(case=case, check=check):
                receipt = {**RECEIPT, **changes}
                self.assertFalse(reference_accepts(receipt, SEAL), "reference accepted")
                self.assert_rejected_by(check, WITNESS, {"plain": g.generate_script(receipt)}, changes)

    def test_tampered_control_proof(self):
        for case, (receipt, check) in PROOF_CASES.items():
            with self.subTest(case=case, check=check):
                self.assertFalse(reference_accepts(receipt, SEAL), "reference accepted")
                self.assert_rejected_by(check, g.build_witness(GEN, receipt, SEAL, HINTS), SCRIPTS)

    def test_tampered_witness(self):
        for case, (witness, check) in WITNESS_CASES.items():
            with self.subTest(case=case, check=check):
                self.assert_rejected_by(check, witness, SCRIPTS)

    def test_item_count(self):
        # The script reads exactly the 762 items: one fewer runs the stack dry, one more is left over at the end.
        for case, witness, error in (
                ("missing item", WITNESS[1:], "Operation not valid with the current stack size"),
                ("extra item", [b"\x00"] + WITNESS, "Stack size must be exactly one after execution")):
            for name, script in SCRIPTS.items():
                with self.subTest(case=case, script=name):
                    self.assertEqual(run(script, witness)["error"], error)

    def test_every_check_is_targeted(self):
        cases = [*SEAL_CASES.values(), *STATEMENT_CASES.values(), *PROOF_CASES.values(), *WITNESS_CASES.values()]
        self.assertEqual({check for _, check in cases} | UNTARGETED, set(g.CHECKS))


if __name__ == "__main__":
    unittest.main()
