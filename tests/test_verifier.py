"""The valid receipt passes; each tampered receipt is rejected, and by the check it targets.

Every Script run uses `bitcoin-util evalscript` with the exact varops budget of its spend (10,000 x weight -
500,000), as consensus would. Every check in the verifier has a label (see generate.Gen.verify), and each case
names the label it targets. The verifier must reject the case, and so must the verifier with every other check
disabled (its VERIFY replaced by DROP), with a VERIFY failing: the labelled check rejects the case on its own. Every
label but z4 is targeted. The full verifier runs as the plain generated script and, when `tools/run.py` has
produced it, as the compressed script in build/verifier.json. The verifier that takes the journal digest from the
stack (generate.Statement's `image_id`) has its own cases at the end.

    python3 -m unittest discover -s tests -v
"""
import copy
import functools
import os
import hashlib
import json
import re
import struct
import sys
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "verifier"), str(ROOT / "tools")]

import generate as g  # noqa: E402
import node  # noqa: E402
import reference as ref  # noqa: E402
from babybear import P  # noqa: E402

RECEIPT = json.loads((ROOT / "fixtures/receipt.json").read_text())
SEAL = (ROOT / "fixtures/seal.bin").read_bytes()
CIRCUIT = ref.load_circuit()
GEN = g.Gen(g.Statement(RECEIPT), CIRCUIT)
HINTS = g.prover_hints(RECEIPT, SEAL)
WITNESS = g.build_witness(GEN, RECEIPT, SEAL, HINTS)
GEN.generate()
LABELS = frozenset(GEN.labels)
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


def flip(word: int) -> bytes:
    """The seal with the low bit of one 32-bit word flipped."""
    b = bytearray(SEAL)
    struct.pack_into("<I", b, 4 * word, struct.unpack_from("<I", b, 4 * word)[0] ^ 1)
    return bytes(b)


def index(name: str) -> int:
    """The witness index of a setup item, or of query 0's item (query 0 lies just below the setup items)."""
    if name in g.SETUP_ITEMS:
        return len(WITNESS) - 1 - g.SETUP_ITEMS.index(name)
    return len(WITNESS) - len(g.SETUP_ITEMS) - 1 - g.QUERY_ITEMS.index(name)


def changed(name: str, edit) -> list[bytes]:
    i = index(name)
    return WITNESS[:i] + [edit(WITNESS[i])] + WITNESS[i + 1:]


def words(b: bytes) -> list[int]:
    return list(struct.unpack(f"<{len(b) // 4}I", b))


def flip_word(b: bytes, i: int = 0) -> bytes:
    w = words(b)
    w[i] ^= 1
    return struct.pack(f"<{len(w)}I", *w)


def plus_p(b: bytes, i: int) -> bytes:
    """Word i re-encoded as itself + P (every canonical word stays below 2^32 that way)."""
    w = words(b)
    w[i] += P
    return struct.pack(f"<{len(w)}I", *w)


def plus_one(b: bytes, first: int, count: int = 1) -> bytes:
    """Words first..first+count-1 plus one, mod P. On an FRI row (word 16 * lane + i is element i's lane) with
    count 16, every evaluation moves by the same unit in one lane, so the next round's goal moves by that unit."""
    w = words(b)
    w[first:first + count] = [(x + 1) % P for x in w[first:first + count]]
    return struct.pack(f"<{len(w)}I", *w)


def last_changed(hex_digest: str, n_bytes: int) -> str:
    """The digest with its last `n_bytes` bytes changed."""
    return hex_digest[:-2 * n_bytes] + "".join(f"{int(hex_digest[k:k + 2], 16) ^ 1:02x}"
                                               for k in range(len(hex_digest) - 2 * n_bytes, len(hex_digest), 2))


def with_proof(**changes) -> dict:
    receipt = copy.deepcopy(RECEIPT)
    receipt["control_inclusion_proof"].update(changes)
    return receipt


RANGE_ITEMS = ["out", "coeff", "final", "accum", "code", "data", "check", "hints", "fri0", "fri1", "fri2"]
MERKLE_ROWS = ["accum", "code", "data", "check", "fri0", "fri1", "fri2"]
OTHER_DIGEST = ["11" * 32] + RECEIPT["control_inclusion_proof"]["digests"][1:]

# A changed seal: (seal, label). The reference verifier must reject it too. Changes to transcript data move every
# query position, so the first Merkle check (query 0's accum row) is what rejects them.
SEAL_CASES = {
    "po2": (flip(32), "po2"),
    "first inner control root word in the output globals": (flip(0), "outputs"),
    "last inner control root word in the output globals": (flip(14), "outputs"),
    "first claim digest half in the output globals": (flip(g.CLAIM_OUT), "outputs"),
    "last claim digest half in the output globals": (flip(g.CLAIM_OUT + 15), "outputs"),
    "code commitment": (flip(W_CODE_TOP + 3), "code root"),
    "out-of-domain coefficients": (flip(W_COEFF + 100), "constraint"),
    "FRI commitment": (flip(W_FRI_TOP + 7), "merkle:accum"),
    "final polynomial": (flip(W_FINAL + 11), "merkle:accum"),
    "query 0 accum Merkle path": (flip(W_QUERY0 + LAYOUT.rows["accum"]), "merkle:accum"),
    "last query FRI path": (flip(W_LAST), "merkle:fri2"),
}
# A receipt for another statement: (changes, label). The Script is generated for the changed statement and given
# the honest witness; the reference verifier is given the changed receipt.
STATEMENT_CASES = {
    "claim digest": ({"claim_digest": "44" * 32}, "outputs"),
    "last byte of the claim digest": ({"claim_digest": last_changed(RECEIPT["claim_digest"], 1)}, "outputs"),
    "inner control root": ({"inner_control_root": "11" * 32}, "outputs"),
    "last word of the inner control root": (
        {"inner_control_root": last_changed(RECEIPT["inner_control_root"], 4)}, "outputs"),
    "control root": ({"control_root": "22" * 32}, "control path"),
}
# A changed control-ID inclusion proof in the receipt: (receipt, label). Both verifiers get the changed receipt.
PROOF_CASES = {
    "control path digest": (with_proof(digests=OTHER_DIGEST), "control path"),
    "control index": (with_proof(index=1), "control path"),
}
# A changed witness item: (witness, label). Rows, paths and hints are query 0's.
WITNESS_CASES = {
    **{f"{n} padded with a zero byte": (changed(n, lambda b: b + b"\0"), f"size:{n}")
       for n in g.SETUP_ITEMS + g.QUERY_ITEMS},
    "control index 256": (changed("ctrl_index", lambda b: b"\x00\x01"), "size:ctrl_index"),
    "truncated out": (changed("out", lambda b: b[:-4]), "size:out"),
    **{f"non-canonical {where} word in {n}": (changed(n, lambda b, i=i: plus_p(b, i)), f"range:{n}")
       for n in RANGE_ITEMS for where, i in (("first", 0), ("second", 1), ("last", -1))},
    **{f"{n} row": (changed(n, flip_word), f"merkle:{n}") for n in MERKLE_ROWS},
    **{f"DEEP hint {c}": (changed("hints", lambda b, c=c: flip_word(b, 4 * c)), f"deep:{c}")
       for c in range(g.CHECK_COMBO + 1)},
    # One lane at a time, so a comparison that skipped a lane would be caught.
    **{f"DEEP hint 0 plus one in lane {k}": (changed("hints", lambda b, k=k: plus_one(b, k)), "fri:0")
       for k in range(4)},
    **{f"fri{r} row shifted in lane {k}": (changed(f"fri{r}", lambda b, k=k: plus_one(b, 16 * k, 16)), label)
       for r, label in enumerate(["fri:1", "fri:2", "final"]) for k in range(4)},
}
# No case targets z4 (z^4 outside the base field): no change to the proof moves the out-of-domain point there.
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
def plan(statement: str) -> dict[int, int]:
    """The generator's first pass for RECEIPT with `statement` changes (JSON): read counts."""
    return g.Gen(g.Statement({**RECEIPT, **json.loads(statement)}), CIRCUIT).generate()[1]


@functools.cache
def only(label: str, statement: str) -> bytes:
    """The plain verifier (for RECEIPT with `statement` changes) with every check but `label` disabled. Disabling
    a check changes no stack access, so the verifier's own first pass plans the second."""
    receipt = {**RECEIPT, **json.loads(statement)}
    return bytes(g.Gen(g.Statement(receipt), CIRCUIT, LABELS - {label}).generate(plan(statement))[0].code)


def run(script: bytes, witness: list[bytes], budget: int | None = None) -> dict:
    return node.evalscript(script, witness, node.spend(script, witness)["varops_budget"] if budget is None else budget)


def run_all(jobs: list[tuple[bytes, list[bytes]]]) -> list[dict]:
    """`run` for each (script, witness), in parallel node processes."""
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        return list(pool.map(lambda job: run(*job), jobs))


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

    def test_single_check_scripts_accept(self):
        # Disabling checks must not break the script: each single-check script accepts the valid witness.
        labels = sorted(LABELS)
        for label, r in zip(labels, run_all([(only(label, "{}"), WITNESS) for label in labels])):
            with self.subTest(label=label):
                self.assertTrue(r["ok"], r["error"])


class Tampered(unittest.TestCase):
    def assert_rejected(self, cases: dict[str, tuple[str, list[bytes], dict[str, bytes], dict]]) -> None:
        """cases: name -> (label, witness, full scripts, statement changes). Each full script must reject the
        witness, and so must the single-check script for `label`, with a VERIFY failing."""
        jobs, keys = [], []
        for case, (label, witness, scripts, statement) in cases.items():
            for name, script in scripts.items():
                jobs.append((script, witness))
                keys.append((case, name))
            jobs.append((only(label, json.dumps(statement, sort_keys=True)), witness))
            keys.append((case, "single check"))
        results = dict(zip(keys, run_all(jobs)))
        for case, (label, _, scripts, _) in cases.items():
            with self.subTest(case=case, label=label):
                for name in scripts:
                    self.assertFalse(results[case, name]["ok"], f"{name} script accepted")
                r = results[case, "single check"]
                self.assertFalse(r["ok"], f"the {label} check alone accepted")
                self.assertRegex(r["error"], VERIFY_FAILED)

    def test_tampered_seal(self):
        # The honest DEEP hints are kept, so the Script sees exactly the tampered seal.
        for case, (seal, _) in SEAL_CASES.items():
            with self.subTest(case=case):
                self.assertFalse(reference_accepts(RECEIPT, seal), "reference accepted")
        self.assert_rejected({case: (label, g.build_witness(GEN, RECEIPT, seal, HINTS), SCRIPTS, {})
                              for case, (seal, label) in SEAL_CASES.items()})

    def test_other_statement(self):
        for case, (changes, _) in STATEMENT_CASES.items():
            with self.subTest(case=case):
                self.assertFalse(reference_accepts({**RECEIPT, **changes}, SEAL), "reference accepted")
        self.assert_rejected({case: (label, WITNESS, {"plain": g.generate_script({**RECEIPT, **changes})}, changes)
                              for case, (changes, label) in STATEMENT_CASES.items()})

    def test_tampered_control_proof(self):
        for case, (receipt, _) in PROOF_CASES.items():
            with self.subTest(case=case):
                self.assertFalse(reference_accepts(receipt, SEAL), "reference accepted")
        self.assert_rejected({case: (label, g.build_witness(GEN, receipt, SEAL, HINTS), SCRIPTS, {})
                              for case, (receipt, label) in PROOF_CASES.items()})

    def test_tampered_witness(self):
        self.assert_rejected({case: (label, witness, SCRIPTS, {}) for case, (witness, label) in WITNESS_CASES.items()})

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
        self.assertEqual({label for _, label in cases} | UNTARGETED, LABELS)


class JournalDigest(unittest.TestCase):
    """The verifier for a guest image: the journal digest is the top stack item and the claim is computed from it."""
    IMAGE = bytes.fromhex(RECEIPT["claim"]["pre"])
    JD = bytes.fromhex(RECEIPT["claim"]["journal_digest"])
    OTHER_IMAGE = IMAGE[:-1] + bytes([IMAGE[-1] ^ 1])
    OTHER_JD = JD[:-1] + bytes([JD[-1] ^ 1])

    def test_claim_digest(self):
        self.assertEqual(ref.claim_digest(self.IMAGE, self.JD).hex(), RECEIPT["claim_digest"])
        self.assertEqual(RECEIPT["claim"]["post"], ref.HALTED.hex())
        self.assertEqual(self.JD, hashlib.sha256(bytes.fromhex(RECEIPT["journal"])).digest())

    def test_script(self):
        script = g.generate_script(RECEIPT, image_id=self.IMAGE)
        alone = g.generate_script(RECEIPT, LABELS - {"outputs"}, self.IMAGE)
        other = g.generate_script(RECEIPT, image_id=self.OTHER_IMAGE)
        other_alone = g.generate_script(RECEIPT, LABELS - {"outputs"}, self.OTHER_IMAGE)
        valid, single, short = run_all([(script, WITNESS + [self.JD]), (alone, WITNESS + [self.JD]),
                                      (script, WITNESS + [self.JD[:-1]])])[:3]
        self.assertTrue(valid["ok"], valid["error"])
        self.assertTrue(single["ok"], single["error"])
        self.assertFalse(run(script, WITNESS + [self.JD], valid["varops"] - 1)["ok"])
        self.assertFalse(short["ok"], "a 31-byte journal digest was accepted")
        # Another journal and another image are other claims: the outputs check rejects them, also on its own.
        cases = {"another journal digest": (script, alone, self.OTHER_JD),
                 "another image": (other, other_alone, self.JD)}
        results = run_all([(s, WITNESS + [jd]) for full, one, jd in cases.values() for s in (full, one)])
        for k, case in enumerate(cases):
            with self.subTest(case=case):
                self.assertFalse(results[2 * k]["ok"], "the script accepted")
                self.assertFalse(results[2 * k + 1]["ok"], "the outputs check alone accepted")
                self.assertRegex(results[2 * k + 1]["error"], VERIFY_FAILED)
        self.assertFalse(run(script, WITNESS)["ok"], "accepted without the journal digest")


if __name__ == "__main__":
    unittest.main()
