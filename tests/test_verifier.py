"""The valid receipt passes; each tampered receipt is rejected, and by the check it targets.

Every Script run uses `bitcoin-util evalscript` with the exact varops budget of its spend (10,000 x weight -
500,000), as consensus would. Every check in the verifier has a label (see generate.Gen.verify), and each case
names the label it targets. The verifier must reject the case, and so must the verifier with every other check
disabled (its VERIFY replaced by DROP), with a VERIFY failing: the labelled check rejects the case on its own. Every
label but z4 is targeted. The full verifier runs as the plain generated script and, when `tools/run.py` has
produced it, as the compressed script in build/verifier.json.

    python3 -m unittest discover -s tests -v
"""
import copy
import functools
import os
import hashlib
import itertools
import json
import re
import struct
import sys
import unittest
import unittest.mock
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "verifier"), str(ROOT / "tools")]

import generate as g  # noqa: E402
import node  # noqa: E402
import reference as ref  # noqa: E402
from babybear import P  # noqa: E402
from script import assemble  # noqa: E402

RECEIPT = json.loads((ROOT / "fixtures/receipt.json").read_text())
SEAL = (ROOT / "fixtures/seal.bin").read_bytes()
CIRCUIT = ref.load_circuit()
GEN = g.Gen(g.Statement(RECEIPT), CIRCUIT)
HINTS = g.prover_hints(RECEIPT, SEAL)
WITNESS = g.build_witness(GEN, RECEIPT, SEAL, HINTS)
GEN.generate()
LABELS = frozenset(GEN.labels)
VERIFY_FAILED = re.compile(r"Script failed an OP_(NUM)?(EQUAL)?VERIFY operation")

# Seal word offsets of the canonical layout (witness.split_seal); the seal opens with the 33 output globals. A
# digest takes eight words, of which the Script gets the first 26 bytes, and a proof-of-work nonce two.
LAYOUT = GEN.layout
W_CODE_TOP = 33
W_COEFF = W_CODE_TOP + 4 * 8 * g.TOP + 2
W_FRI_TOP = W_COEFF + LAYOUT.coeff_words + 2
W_FINAL = W_FRI_TOP + 3 * (8 * g.TOP + 2)
W_QUERY0 = W_FINAL + 4 * 64 + 2
QUERY_WORDS = sum(LAYOUT.rows.values()) + 4 * 8 * g.TRACE_LEVELS + 3 * 64 + 8 * sum(g.FRI_LEVELS)
W_LAST = W_QUERY0 + ref.QUERIES * QUERY_WORDS - 1
POW = [n[4:] for n in g.SETUP_ITEMS if n.startswith("pow_")]  # the proofs of work in transcript order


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


def changed(name: str, edit, witness: list[bytes] | None = None) -> list[bytes]:
    i, witness = index(name), witness or WITNESS
    return witness[:i] + [edit(witness[i])] + witness[i + 1:]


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
    """Words first..first+count-1 plus one, mod P."""
    w = words(b)
    w[first:first + count] = [(x + 1) % P for x in w[first:first + count]]
    return struct.pack(f"<{len(w)}I", *w)


def goal_plus_one(lane: int, rounds: int) -> list[bytes]:
    """Query 0 with its first FRI goal, and the goals of the next `rounds` rounds, plus one in `lane`. DEEP hint 0
    moves the first goal. The script puts each goal into its row as the queried element; adding the same to the
    lane's 15 other words (an FRI row item has 15 words per lane) moves the whole row by a constant, and so its
    fold, the next goal, by the same constant in the same lane."""
    witness = changed("hints", lambda b: plus_one(b, lane))
    for r in range(rounds):
        witness = changed(f"fri{r}", lambda b: plus_one(b, 15 * lane, 15), witness)
    return witness


def last_changed(hex_digest: str, n_bytes: int) -> str:
    """The digest with its last `n_bytes` bytes changed."""
    return hex_digest[:-2 * n_bytes] + "".join(f"{int(hex_digest[k:k + 2], 16) ^ 1:02x}"
                                               for k in range(len(hex_digest) - 2 * n_bytes, len(hex_digest), 2))


def weak_nonces() -> dict[str, tuple[int, bytes]]:
    """For each proof of work, (bits, the seal with a nonce that zeroes the low `bits` bits of the proof-of-work
    words but not all the bits asked for): one bit short, or 20 bits where finding that would take too long."""
    calls, check_pow = [], ref.ReadIOP.check_pow

    def record(iop: ref.ReadIOP, target: int) -> None:
        calls.append((iop.pos, target, iop.rng.pool0, iop.rng.pool1))
        check_pow(iop, target)

    with unittest.mock.patch.object(ref.ReadIOP, "check_pow", record):
        ref.verify_receipt(RECEIPT, SEAL)
    out = {}
    for name, (offset, target, pool0, pool1) in zip(POW, calls, strict=True):
        bits, head = min(target - 1, 20), int.from_bytes(pool0[:8], "little")
        for nonce in itertools.count():
            word = int.from_bytes(ref.sha((head ^ nonce).to_bytes(8, "little") + pool0[8:] + pool1)[:8], "little")
            if word % (1 << target) and word % (1 << bits) == 0:
                seal = bytearray(SEAL)
                struct.pack_into("<Q", seal, 4 * offset, nonce)
                out[name] = (bits, bytes(seal))
                break
    return out


def with_proof(**changes) -> dict:
    receipt = copy.deepcopy(RECEIPT)
    receipt["control_inclusion_proof"].update(changes)
    return receipt


RANGE_ITEMS = ["out", "coeff", "final", "accum", "code", "data", "check", "hints", "fri0", "fri1", "fri2"]
MERKLE_ROWS = ["accum", "code", "data", "check", "fri0", "fri1", "fri2"]
OTHER_DIGEST = ["11" * 26 + "00" * 6] + RECEIPT["control_inclusion_proof"]["digests"][1:]

# A changed seal: (seal, label). The reference verifier must reject it too. A change to transcript data fails
# the next proof of work.
SEAL_CASES = {
    "po2": (flip(32), "po2"),
    "first inner control root word in the output globals": (flip(0), "outputs"),
    "last inner control root word in the output globals": (flip(14), "outputs"),
    "first claim digest half in the output globals": (flip(g.CLAIM_OUT), "outputs"),
    "last claim digest half in the output globals": (flip(g.CLAIM_OUT + 15), "outputs"),
    "code commitment": (flip(W_CODE_TOP + 3), "code root"),
    "out-of-domain coefficients": (flip(W_COEFF + 100), "constraint"),
    "FRI commitment": (flip(W_FRI_TOP + 5), "pow:fold0"),
    "final polynomial": (flip(W_FINAL + 11), "pow:query"),
    **{f"{n} proof-of-work nonce for {bits} bits": (seal, f"pow:{n}") for n, (bits, seal) in weak_nonces().items()},
    "query 0 accum Merkle path": (flip(W_QUERY0 + LAYOUT.rows["accum"]), "merkle:accum"),
    # W_LAST - 2 is the last word of the last digest that lies wholly in its first 26 bytes.
    "last query FRI path": (flip(W_LAST - 2), "merkle:fri2"),
}
# A receipt for another statement: (changes, label). The Script is generated for the changed statement and given
# the honest witness; the reference verifier is given the changed receipt.
STATEMENT_CASES = {
    "claim digest": ({"claim_digest": "44" * 32}, "outputs"),
    "last byte of the claim digest": ({"claim_digest": last_changed(RECEIPT["claim_digest"], 1)}, "outputs"),
    "inner control root": ({"inner_control_root": "11" * 32}, "outputs"),
    "last word of the inner control root": (
        {"inner_control_root": last_changed(RECEIPT["inner_control_root"], 4)}, "outputs"),
    "control root": ({"control_root": "22" * 26 + "00" * 6}, "control path"),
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
    # One lane at a time: each goal goes into an FRI row, and the last is compared with the final polynomial, so
    # that row's Merkle check or the final check must reject a goal moved in any one lane.
    **{f"goal {r} plus one in lane {k}": (goal_plus_one(k, r), label)
       for r, label in enumerate(["merkle:fri0", "merkle:fri1", "merkle:fri2", "final"]) for k in range(4)},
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


def reference_pow_accepts(bits: int, word: int) -> bool:
    """The reference's proof-of-work check for `bits` bits on the two transcript words in `word`."""
    iop = ref.ReadIOP([0, 0])
    iop.rng = unittest.mock.Mock(**{"next_u32.side_effect": [word % 2 ** 32, word >> 32]})
    try:
        iop.check_pow(bits)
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

    def test_proof_of_work_checks_every_bit(self):
        # The cases with a weak nonce reach the low 20 bits only. Here each proof of work's check runs alone on
        # transcript words with one bit set, as Script and in the reference: it passes for the first bit above
        # the proof of work's bits and for none below. The script makes these six checks, in transcript order.
        cases = [(kind, bit) for kind, bits in ref.POW_BITS.items() for bit in range(bits + 1)]
        results = run_all([(bytes(assemble([*g.POW_LOW_BITS[kind], 0, "NUMEQUAL"]).code),
                            [(1 << bit).to_bytes(32, "little")]) for kind, bit in cases])
        for (kind, bit), r in zip(cases, results):
            with self.subTest(kind=kind, bit=bit):
                self.assertEqual(r["ok"], bit == ref.POW_BITS[kind], r["error"])
                self.assertEqual(reference_pow_accepts(ref.POW_BITS[kind], 1 << bit), bit == ref.POW_BITS[kind])
        check = {kind: bytes(assemble([*ops, 0, "NUMEQUALVERIFY"]).code) for kind, ops in g.POW_LOW_BITS.items()}
        found = sorted({(m.start(), c) for c in check.values() for m in re.finditer(re.escape(c), SCRIPTS["plain"])})
        self.assertEqual([c for _, c in found], [check[k] for k in ("deep", "batch", "fold", "fold", "fold", "query")])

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

    def test_digest_tails(self):
        # A digest's last six bytes must be zero in the seal and in the statement. The witness and the script
        # leave them out, so the reference verifier and the generator reject them.
        seal = flip(W_FRI_TOP + 7)
        self.assertFalse(reference_accepts(RECEIPT, seal))
        self.assertRaises(ref.VerifyError, g.build_witness, GEN, RECEIPT, seal, HINTS)
        for field in ("control_id", "control_root"):
            receipt = {**RECEIPT, field: RECEIPT[field][:2 * ref.DIGEST] + "ff" * (32 - ref.DIGEST)}
            self.assertFalse(reference_accepts(receipt, SEAL))
            self.assertRaises(ref.VerifyError, g.Statement, receipt)

    def test_tampered_witness(self):
        self.assert_rejected({case: (label, witness, SCRIPTS, {}) for case, (witness, label) in WITNESS_CASES.items()})

    def test_item_count(self):
        # The script reads exactly the 318 items: one fewer runs the stack dry, one more is left over at the end.
        for case, witness, error in (
                ("missing item", WITNESS[1:], "Operation not valid with the current stack size"),
                ("extra item", [b"\x00"] + WITNESS, "Stack size must be exactly one after execution")):
            for name, script in SCRIPTS.items():
                with self.subTest(case=case, script=name):
                    self.assertEqual(run(script, witness)["error"], error)

    def test_every_check_is_targeted(self):
        cases = [*SEAL_CASES.values(), *STATEMENT_CASES.values(), *PROOF_CASES.values(), *WITNESS_CASES.values()]
        self.assertEqual({label for _, label in cases} | UNTARGETED, LABELS)


if __name__ == "__main__":
    unittest.main()
