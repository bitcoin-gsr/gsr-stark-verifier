"""The fixture's proof passes; each tampered one is refused, and by the check it targets.

Every check in the script has a label (generate.Gen.verify) and every case names the one it targets. The verifier must
refuse the case, and so must the verifier with every other check disabled (its VERIFY replaced by DROP). Every label
but xi is targeted; `Arithmetic` tests the xi check on its own, and the packed arithmetic at its bounds. Scripts run
through `bitcoin-util evalscript` with the exact varops budget of their spend.

    python3 -m unittest discover -s zisk/tests -v
"""
import functools
import math
import multiprocessing
import os
import random
import re
import sys
import unittest
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from pathlib import Path

ZISK = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ZISK / "verifier"), str(ZISK.parent / "tools")]

import generate as g  # noqa: E402
import goldilocks as gl  # noqa: E402
import node  # noqa: E402
import packed as pk  # noqa: E402
import reference as ref  # noqa: E402
from field import SUBTRACT, Field, Macros  # noqa: E402
from goldilocks import P  # noqa: E402
from script import Asm, V, assemble, num  # noqa: E402

CIRCUIT = ref.load_circuit()
SHAPE = ref.Shape(CIRCUIT)
DATA = (ZISK / "fixtures/proof.bin").read_bytes()
PROOF = ref.split(DATA, SHAPE)
CHALLENGES, _, SEED, _ = ref.replay(SHAPE, PROOF, [ref.top_root(t["top"]) for t in PROOF["trees"]])
PUBLICS, CONST_TOP = PROOF["publics"], PROOF["trees"][0]["top"]
WITNESS = g.build_witness(CIRCUIT, DATA)
GEN = g.Gen(CIRCUIT, PUBLICS, CONST_TOP)
PLANS = GEN.generate()[1]
SCRIPT = bytes(GEN.generate(PLANS)[0].code)
LABELS = frozenset(GEN.labels)
# No case targets xi (the opening point outside the base field): no change to the proof moves it there.
UNTARGETED = {"xi"}
VERIFY_FAILED = re.compile(r"Script failed an OP_(NUM)?(EQUAL)?VERIFY operation")


def index(name: str, query: int = 0) -> int:
    if name in g.SETUP_ITEMS:
        return len(WITNESS) - 1 - g.SETUP_ITEMS.index(name)
    return len(WITNESS) - len(g.SETUP_ITEMS) - query * len(g.QUERY_ITEMS) - 1 - g.QUERY_ITEMS.index(name)


def changed(name: str, edit, query: int = 0, witness: list[bytes] = WITNESS) -> list[bytes]:
    i = index(name, query)
    return witness[:i] + [edit(witness[i])] + witness[i + 1:]


def flip(at: int = 0):
    return lambda b: b[:at] + bytes([b[at] ^ 1]) + b[at + 1:]


def plus(value: tuple, at: int | None = None):
    """Every extension element of an item, or only element `at`, plus `value`."""
    def edit(b: bytes) -> bytes:
        ws = ref.words(b)
        for i in range(len(ws)) if at is None else range(3 * at, 3 * at + 3):
            ws[i] = (ws[i] + value[i % 3]) % P
        return ref.to_bytes(ws)
    return edit


def moved_goal(lane: int, rounds: int) -> list[bytes]:
    """Query 0 with the goals of the first `rounds` folds plus one in `lane`: a constant added to a whole coset adds
    itself to its fold. The queried element of the later rows is not in the witness, the script puts it there."""
    witness = WITNESS
    for r in range(rounds):
        witness = changed(f"row{4 + r}", plus(gl.power((0, 1, 0), lane)), 0, witness)
    return witness


def weak_nonce() -> bytes:
    """A nonce that leaves 16 of the proof of work's 27 bits zero, and not all of them."""
    for nonce in range(1 << 24):
        top = ref.words(ref.sha(SEED[:24] + nonce.to_bytes(8, "little") + bytes(32)))[0] >> (64 - SHAPE.pow_bits)
        if top and top < 1 << (SHAPE.pow_bits - 16):
            return nonce.to_bytes(8, "little")
    raise AssertionError


def constraint_moved(k: int) -> list[bytes]:
    """The evaluations with the first quotient piece moved so that the constraint check's right side changes in
    coefficient k alone. The constraints' own evaluations, and the challenges they use, stay as they are."""
    i = CIRCUIT["quotient"][0]
    assert all(["eval", i] not in step[2:] for step in CIRCUIT["constraints"])
    xn = gl.power(CHALLENGES[3], 1 << SHAPE.n_bits)
    return changed("evals", plus(gl.mul(gl.power((0, 1, 0), k), gl.inv(gl.sub(xn, gl.ONE))), i))


CASES = {
    **{f"{n} padded with a zero byte": (changed(n, lambda b: b + b"\0"), f"size {n}")
       for n in g.SETUP_ITEMS + g.QUERY_ITEMS},
    **{f"{n} one byte short": (changed(n, lambda b: b[:-1]), f"size {n}") for n in g.SETUP_ITEMS + g.QUERY_ITEMS},
    # Row 4's queried element is f_0(x): the DEEP check alone refuses a change in any coefficient.
    **{f"f_0(x) coefficient {k}": (moved_goal(k, 1), "deep") for k in range(3)},
    **{f"tree {i} row": (changed(f"row{i}", flip()), f"merkle {i}") for i in range(7)},
    **{f"tree {i} path, level {k}": (changed(f"path{i}", flip(32 * k)), f"merkle {i}")
       for i in range(7) for k in (0, SHAPE.levels[i] - 1)},
    **{f"row {i} columns the opening checks read": (changed(f"row{i}", flip(8 * (SHAPE.tree_widths[i] - 1))), "deep")
       for i in range(4)},
    **{f"goal {r} plus one in coefficient {k}": (moved_goal(k, r), label)
       for r, label in ((1, "merkle 5"), (2, "merkle 6"), (3, "final")) for k in range(3)},
    **{f"tree {i} top node": (changed(f"top{i}", flip(32 * j)), "proof of work") for i in range(1, 7) for j in (0, 31)},
    "evaluations, seen by the constraints": (changed("evals", flip()), "constraint"),
    **{f"constraint check, coefficient {k} alone": (constraint_moved(k), "constraint") for k in range(3)},
    "evaluations, seen by the transcript": (changed("evals", flip()), "proof of work"),
    "final polynomial": (changed("final", flip()), "proof of work"),
    "nonce": (changed("nonce", flip()), "proof of work"),
    "nonce for 16 bits": (changed("nonce", lambda _: weak_nonce()), "proof of work"),
}


def parallel(function, args) -> list:
    """`function` over `args` in forked processes, which inherit this module's constants."""
    with ProcessPoolExecutor(os.cpu_count(), multiprocessing.get_context("fork")) as pool:
        return list(pool.map(function, args, chunksize=4))


def only_one(label: str) -> bytes:
    """The verifier with every check but `label` disabled, which changes no stack access and so no plan."""
    return bytes(g.Gen(CIRCUIT, PUBLICS, CONST_TOP, LABELS - {label}).generate(PLANS)[0].code)


@functools.cache
def only() -> dict[str, bytes]:
    return dict(zip(sorted(LABELS), parallel(only_one, sorted(LABELS))))


def for_statement(publics: bytes) -> bytes:
    return g.generate_script(g.Gen(CIRCUIT, publics, CONST_TOP))


def run_all(jobs: list[tuple[bytes, list[bytes]]]) -> list[dict]:
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        return list(pool.map(lambda j: node.evalscript(*j, node.spend(*j)["varops_budget"]), jobs))


def reference_accepts(data: bytes, circuit: dict = CIRCUIT) -> bool:
    try:
        ref.verify(circuit, data)
        return True
    except ref.VerifyError:
        return False


class Valid(unittest.TestCase):
    def test_accepted(self):
        self.assertTrue(reference_accepts(DATA))
        result, = run_all([(SCRIPT, WITNESS)])
        self.assertTrue(result["ok"], result["error"])

    def test_single_check_scripts_accept(self):
        for label, r in zip(only(), run_all([(script, WITNESS) for script in only().values()])):
            with self.subTest(label=label):
                self.assertTrue(r["ok"], r["error"])


class Tampered(unittest.TestCase):
    def test_refused_by_the_targeted_check(self):
        full = run_all([(SCRIPT, w) for w, _ in CASES.values()])
        single = run_all([(only()[label], w) for w, label in CASES.values()])
        for case, a, b in zip(CASES, full, single):
            with self.subTest(case=case):
                self.assertFalse(a["ok"], "accepted")
                self.assertFalse(b["ok"], f"{CASES[case][1]} alone accepted")
                self.assertRegex(b["error"], VERIFY_FAILED)

    def test_every_check_is_targeted(self):
        self.assertEqual({label for _, label in CASES.values()} | UNTARGETED, LABELS)

    def test_every_query_is_checked(self):
        jobs = [(SCRIPT, changed(f"row{q % 7}", flip(), q)) for q in range(SHAPE.queries)]
        self.assertEqual([r["ok"] for r in run_all(jobs)], [False] * SHAPE.queries)

    def test_item_count(self):
        for witness in (WITNESS[1:], [b""] + WITNESS):
            self.assertFalse(run_all([(SCRIPT, witness)])[0]["ok"])

    def test_same_verdict_as_the_reference(self):
        # One flipped bit anywhere between the kind word and the trailer. The script never sees the parts of the file
        # that it computes itself: the committed roots, and the queried elements of the later folds' rows. It then
        # gets the honest witness.
        roots = [DATA.index(root) for root in PROOF["roots"]]
        offsets = random.Random(1).sample(range(16, len(DATA) - 80), 60)
        files = [flip(o)(DATA) for o in offsets]
        self.assertEqual(parallel(reference_accepts, files), [False] * len(files))
        jobs, where = [], []
        for o, data in zip(offsets, files):
            if o < 16 + len(PUBLICS):
                jobs.append((for_statement(data[16:16 + len(PUBLICS)]), WITNESS))
            elif (witness := g.build_witness(CIRCUIT, data)) != WITNESS:
                jobs.append((SCRIPT, witness))
            else:
                proof = ref.split(data, SHAPE)
                rows = [proof["trees"][i]["rows"] != PROOF["trees"][i]["rows"] for i in range(7)]
                self.assertTrue(rows in ([i == 5 for i in range(7)], [i == 6 for i in range(7)])
                                or any(r <= o < r + 32 for r in roots), o)
                continue
            where.append(o)
        self.assertGreater(len(where), 50)
        for o, r in zip(where, run_all(jobs)):
            self.assertFalse(r["ok"], o)

    def test_other_statement(self):
        # Every public value is part of the statement: the honest proof does not pass for any other.
        scripts = parallel(for_statement, [flip(8 * i)(PUBLICS) for i in range(SHAPE.publics)])
        self.assertEqual([r["ok"] for r in run_all([(s, WITNESS) for s in scripts])], [False] * SHAPE.publics)

    def test_public_values_are_canonical(self):
        # Public value 4, which is 32, as 32 + p: the same in the arithmetic, but hashed differently.
        publics = ref.words(PUBLICS)
        self.assertEqual(publics[4], 32)
        publics[4] += P
        self.assertRaises(AssertionError, g.Gen, CIRCUIT, ref.to_bytes(publics), CONST_TOP)

    def test_other_key(self):
        self.assertFalse(reference_accepts(DATA, {**CIRCUIT, "verkey": [1, 2, 3, 4]}))
        self.assertRaises(AssertionError, g.Gen, {**CIRCUIT, "verkey": [1, 2, 3, 4]}, PUBLICS, CONST_TOP)


def fragment(build, expected: tuple, *inputs: tuple[list, int, bool]) -> tuple[bytes, list[bytes]]:
    """A script that leaves 1 if `build(field, operands)` returns `expected`, and its witness. An input is (lanes,
    bound, extension)."""
    vs = [V("in", bound, ext) for _, bound, ext in inputs]
    a, macros = Asm(vs), Macros()
    f = Field(a, macros)
    a.roll(build(f, vs))
    a.push(pk.pack([x % P for x in expected]))
    ok = a.op("NUMEQUAL", 2, V("ok")).top()
    while len(a.st) > 1:  # without a plan every read copies, so the inputs and partial results are still there
        f.raw(["SWAP", "DROP"], 2, ok)
    return bytes(macros.declarations().extend(a.s).code), [num(pk.pack(lanes)) for lanes, _, _ in inputs]


class Arithmetic(unittest.TestCase):
    """The packed arithmetic at the bounds the generator relies on."""

    def test_at_the_bounds(self):
        top = (1 << pk.BARRETT_BITS) - 1
        v = math.isqrt(pk.EXT_PRODUCT) - 1
        w = pk.EXT_PRODUCT // pk.REDUCED - 1
        wide, below_3p, a, b = (top, 0, top - P), (3 * P - 1, 2 * P, P - 1), (v, v - 1, v - 2), (v - 3, v, v - 1)
        cases = {
            "reduce, lanes up to 2^143": fragment(lambda f, x: f.canon(x[0]), wide, (wide, 1 << pk.BARRETT_BITS, True)),
            "canonical form below 3p": fragment(lambda f, x: f.canon(x[0]), below_3p, (below_3p, pk.REDUCED, True)),
            "product at the largest equal bounds": fragment(lambda f, x: f.canon(f.mul(*x)), gl.mul(a, b),
                                                            (a, v + 1, True), (b, v + 1, True)),
            "product of a reduced and a large operand": fragment(
                lambda f, x: f.canon(f.mul(*x)), gl.mul((3 * P - 1,) * 3, (w,) * 3),
                ([3 * P - 1] * 3, pk.REDUCED, True), ([w] * 3, w + 1, True)),
        }
        # x - y for the largest y each subtraction takes, and past it
        for _, k in SUBTRACT:
            for y in (k - 1, 2 * k - 1):
                cases[f"0 minus {y.bit_length()}-bit lanes"] = fragment(
                    lambda f, x: f.canon(f.sub(*x)), (-y,) * 3, ([0], 1, False), ([y] * 3, y + 1, True))
        for name, r in zip(cases, run_all(list(cases.values()))):
            with self.subTest(case=name):
                self.assertTrue(r["ok"], r["error"])

    def test_xi_outside_the_base_field(self):
        """The check that xi has a nonzero upper lane, on xi's canonical form: the DEEP check divides by x - xi w^o."""
        self.assertEqual(SCRIPT.count(bytes(assemble([pk.W, "RSHIFT", "VERIFY"]).code)), 1)
        in_base_field = {(3, 0, 0): True, (3, P, P): True, (3, 2 * P, 0): True, (3, 1, 0): False, (3, 0, 1): False,
                         (3, P + 1, 0): False}
        jobs = [fragment(lambda f, x: f.raw(g.XI_CHECK, 1, V("upper")), [0], (lanes, 1 << 64, True))
                for lanes in in_base_field]
        for (lanes, inside), r in zip(in_base_field.items(), run_all(jobs)):
            with self.subTest(xi=lanes):
                self.assertEqual(r["ok"], inside, r["error"])

    def test_proof_of_work_reads_every_bit(self):
        ops = g.pow_check(SHAPE.pow_bits)
        self.assertEqual(SCRIPT.count(bytes(assemble([*ops, "NUMEQUALVERIFY"]).code)), 1)
        words = [1 << b for b in range(64)] + [P, P + 1, (1 << 64) - 1]
        script = bytes(assemble([*ops, "NUMEQUAL"]).code)
        results = run_all([(script, [w.to_bytes(8, "little") + bytes(24)]) for w in words])
        for w, r in zip(words, results):
            with self.subTest(word=hex(w)):
                self.assertEqual(r["ok"], w < 1 << (64 - SHAPE.pow_bits))


if __name__ == "__main__":
    unittest.main()
