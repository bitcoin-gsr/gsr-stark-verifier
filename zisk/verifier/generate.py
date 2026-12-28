"""Generate the Tapleaf 0xC2 verifier for ZisK's last proof under SHA-256 (see reference.py).

The script is specialized to one circuit (fixtures/circuit.json: the geometry, the constraints and the verification
key) and to one statement, the proof's 68 public values. It also embeds the top nodes of the constants' tree, which
the generator checks against the key. The rest of the proof is witness.

Everything that does not depend on a query is computed once and stays on the stack for the query macro, which runs
once per query. DEEP is checked without a division: f_0(x) is a sum of fractions over the openings, which the script
adds up as one numerator and one denominator.
"""
import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[2] / "verifier"))

import goldilocks as gl  # noqa: E402
import packed as pk  # noqa: E402
import reference as ref  # noqa: E402
from field import Field, Macros  # noqa: E402
from goldilocks import P  # noqa: E402
from packed import ELEMENT, MOD, SPREAD  # noqa: E402
from script import Asm, Script, V  # noqa: E402

BIG = 1 << 16  # SUBSTR to the end of any item here
SQUARE = ("square", ["DUP", "MUL", MOD])
# (power w pos -- power * w^(pos's low bit), w^2, pos / 2). Adding 0 cuts AND's result to one byte, as IF requires.
POWER_STEP = ("power step", ["DUP", 1, "AND", 0, "ADD", "IF", "ROT", 2, "PICK", "MUL", MOD, "ROT", "ROT", "ENDIF",
                             "SWAP", SQUARE, "SWAP", "2DIV"])
# (path index node -- path's rest, index / 2, parent)
MERKLE_STEP = ("merkle step", [2, "PICK", 32, "LEFT", 2, "PICK", 1, "AND", 0, "ADD", "IF", "SWAP", "ENDIF", "CAT",
                               "SHA256", "ROT", 32, BIG, "SUBSTR", "ROT", "2DIV", "ROT"])
# (bytes -- the first element packed, the other bytes)
PEEL = ("peel", ["DUP", 24, "LEFT", SPREAD, "SWAP", 24, BIG, "SUBSTR"])
# (low high -- high * 2^480 + low)
APPEND = ("append", [pk.LANES * pk.W, "LSHIFT", "ADD"])
# (transcript -- its first 64 bytes of output)
OUTPUT2 = ("output", ["SHA256", "DUP", (1).to_bytes(4, "little"), "CAT", "SHA256", "CAT"])
TREES = range(7)  # the constants', the three stages', the three folds'
SETUP_ITEMS = ["top1", "top2", "top3", "evals", "top4", "top5", "top6", "final", "nonce"]
QUERY_ITEMS = [f"{part}{i}" for i in TREES for part in ("path", "row")]


# (xi -- its upper lanes, once reduced): nonzero when xi is outside the base field
XI_CHECK = [pk.CANON, pk.W, "RSHIFT"]


def pow_check(bits: int) -> list:
    """(digest -- its first word's top `bits` bits, 0): the proof of work holds when they are equal. The word is read as
    it stands, not reduced."""
    return [8, "LEFT", 64 - bits, "RSHIFT", 0]


class Gen:
    def __init__(self, circuit: dict, publics: bytes, const_top: bytes, disabled: frozenset[str] = frozenset()) -> None:
        """`disabled`: labels of checks whose VERIFY becomes DROP. Tests use it to show which check refuses a bad
        witness; the verifier itself disables nothing."""
        self.c, self.shape, self.publics, self.const_top = circuit, ref.Shape(circuit), publics, const_top
        assert all(w < P for w in ref.words(publics)), "a public value is not a canonical field element"
        assert ref.top_root(const_top) == ref.to_bytes(circuit["verkey"])
        self.disabled, self.labels = disabled, set()

    def verify(self, label: str, op: str = "") -> list:
        self.labels.add(label)
        if label in self.disabled:
            return [op, "DROP"] if op else ["DROP"]
        return [op + "VERIFY"]

    def size_check(self, f: Field, v: V, n: int) -> None:
        f.a.roll(v)
        f.raw(["SIZE", n, *self.verify("size " + v.tag, "NUMEQUAL")], 0)

    def equal(self, f: Field, label: str, x: V, y: V) -> None:
        """x = y as extension elements."""
        f.canon(y)
        f.canon(x)
        f.raw(self.verify(label, "NUMEQUAL"), 2)

    # ---- the constraints at xi ----
    def constraints(self, f: Field, challenges: list[V], evals: list[V]) -> V:
        tmp: dict = {}

        values = {"tmp": tmp, "eval": evals, "challenge": challenges, "public": ref.words(self.publics)}

        def operand(kind: str, i: int):
            return i if kind == "number" else values[kind][i]

        for op, dest, a, b in self.c["constraints"]:
            x, y = operand(*a), operand(*b)
            # x - 0 is x: most public values are zero, which is why the script's size depends on the statement
            tmp[dest] = x if (op, y) == ("sub", 0) else {"add": f.add, "sub": f.sub, "mul": f.mul}[op](x, y)
        return tmp[dest]

    # ---- one query ----
    def merkle(self, f: Field, i: int, row: V, path: V, pos: V, top: V) -> None:
        a, levels, domain = f.a, self.shape.levels[i], self.shape.tree_domains[i]
        self.size_check(f, path, 32 * levels)
        a.pick(pos)
        if domain < self.shape.domains[0]:
            f.raw([(1 << domain) - 1, "AND"], 1, V("index"))
        a.pick(row)
        f.raw(["SHA256", (levels, [MERKLE_STEP])], 3, V("rest"), V("index"), V("node"))
        a.pick(top)
        f.raw(["ROT", 32, "MUL", 32, "SUBSTR", *self.verify(f"merkle {i}", "EQUAL"), "DROP"], 4)

    def fold(self, f: Field, row: V, k: int, at: V) -> V:
        """The value at `at` of the polynomial of degree < 2^k that takes the row's 2^k values on <w_k>."""
        level = []
        for j in range(1 << k):
            f.a.pick(row)
            level.append(f.raw([24 * j, 24, "SUBSTR", SPREAD], 1, V("v", 1 << 64, True)))
        root = pow(gl.w(k), P - 2, P)
        while len(level) > 1:
            half, nxt = len(level) // 2, []
            for i in range(half):
                odd = f.sub(level[i], level[i + half])
                if i:
                    odd = f.mul(odd, pow(root, i, P))
                even = f.add(level[i], level[i + half])
                nxt.append(f.add(even, f.mul(odd, at)))
            level, root = nxt, root * root % P
            if half > 1:
                at = f.mul(at, at)
        return f.reduce(f.mul(level[0], pow(1 << k, P - 2, P)))

    def deep(self, f: Field, pv: dict, rows: list[V], x: V, value: V) -> None:
        """The first fold's queried element is f_0(x), a sum of fractions over the openings, kept as one fraction."""
        a = f.a

        def column(tree: int, col: int, dim: int) -> V:
            a.pick(rows[tree])
            v = f.raw([8 * col, 8 * dim, "SUBSTR", *([SPREAD] if dim == 3 else [])], 1, V("v", 1 << 64, dim == 3))
            return f.mul(v, pv["power_of"][tree, col, dim])

        together: dict[tuple, list] = {}  # the columns opened at the same points
        for key, points in self.shape.columns.items():
            together.setdefault(tuple(points), []).append(key)
        batches = {points: f.reduce(f.sum([column(*key) for key in keys])) for points, keys in together.items()}
        top = bottom = None
        for o, (minus_zero, claimed) in enumerate(zip(pv["minus_zeros"], pv["batched"])):
            num = f.sub(f.sum([a.pick(batch) for points, batch in batches.items() if o in points]), claimed)
            d = f.add(minus_zero, x)
            if o:
                num = f.add(f.mul(num, bottom), f.mul(f.mul(top, d), pv["vf1"]))
                d = f.mul(bottom, d)
            top, bottom = num, d
        self.equal(f, "deep", f.mul(value, bottom), top)

    def final_value(self, f: Field, pv: dict, last: V) -> V:
        """The final polynomial at `last`: fold its upper half onto the lower, all lanes at once, until one element
        is left."""
        a, n = f.a, self.shape.final
        powers = [last]
        while 2 << len(powers) <= n:
            a.pick(powers[-1])
            powers.append(f.raw([SQUARE], 1, V("x", P)))
        poly = pv["final"]
        for x in reversed(powers):
            n //= 2
            a.pick(poly)
            f.raw(["DUP", n * ELEMENT, "LEFT", "SWAP", n * ELEMENT, BIG, "SUBSTR"], 1, V("low"), V("high"))
            a.pick(x)
            f.raw(["MUL", "ADD", "DUP", 64, "RSHIFT"], 3, V("sum"), V("shifted"))
            a.pick(pv["mask"])
            poly = f.raw([n * ELEMENT, "LEFT", pk.MASKED_BARRETT], 3, V("poly"))
        return a.relabel(V("final", pk.REDUCED, True))

    def query(self, macros: Macros, persist: list[V], pv: dict, plan: dict | None) -> tuple[Script, dict]:
        shape = self.shape
        items = {n: V(n) for n in QUERY_ITEMS}
        pos = V("pos", 1 << shape.domains[0])
        a = Asm([items[n] for n in reversed(QUERY_ITEMS)] + persist + [pos], plan)
        f = Field(a, macros)
        base = shape.domains[0]
        power = ("power", [1, "ROT", "ROT", (base, [POWER_STEP]), "2DROP"])
        root = gl.w(base)
        a.push(root)
        a.pick(pos)
        u = f.raw([power], 2, V("u", P))
        a.push(pow(root, P - 2, P))
        a.pick(pos)
        inv = f.raw([power], 2, V("inv", P))

        rows = [items[f"row{i}"] for i in TREES]
        for i in range(4):
            self.size_check(f, rows[i], 8 * shape.tree_widths[i])
            self.merkle(f, i, rows[i], items[f"path{i}"], pos, pv["tops"][i])

        goal = None
        for r, k in enumerate(shape.folds):
            i = 4 + r
            row = rows[i]
            a.pick(pos)
            quot = f.raw([shape.domains[r + 1], "RSHIFT", (1 << k) - 1, "AND"], 1, V("quot"))
            if r == 0:
                self.size_check(f, row, 24 << k)
                a.pick(row)
                a.pick(quot)
                value = f.raw([24, "MUL", 24, "SUBSTR", SPREAD], 2, V("f0", 1 << 64, True))
                a.pick(u)
                x = f.raw([gl.SHIFT, "MUL", MOD], 1, V("x", P))
                self.deep(f, pv, rows, x, value)
            else:
                # The witness row lacks the queried element: the script puts the one it computed in its place.
                self.size_check(f, row, (24 << k) - 24)
                a.pick(quot)
                f.raw([24, "MUL"], 1, V("at"))
                f.raw([("split", ["OVER", "OVER", BIG, "SUBSTR", "ROT", "ROT", "LEFT"])], 2, V("tail"), V("head"))
                f.canon(goal)
                row = f.raw([pk.WORDS, "CAT", "SWAP", "CAT"], 3, V("row"))
            self.merkle(f, i, row, items[f"path{i}"], pos, pv["tops"][i])
            # The inverse of the coset's first point: from the last round's, and w_k = 2^(192 / 2^k).
            inv = a.roll(inv)
            if r == 0:
                f.raw([pow(gl.SHIFT, P - 2, P), "MUL", MOD], 1, V("inv", P))
            else:
                f.raw([(shape.folds[r - 1], [SQUARE])], 1, V("inv", P))
            assert gl.w(k) == pow(2, 192 >> k, P)
            a.roll(quot)
            inv = f.raw([192 >> k, "MUL", "LSHIFT", MOD], 2, V("inv", P))
            goal = self.fold(f, row, k, f.reduce(f.mul(pv["folds"][r], inv)))

        a.roll(u)
        last = f.raw([(base - shape.domains[-1], [SQUARE])], 1, V("last", P))
        self.equal(f, "final", self.final_value(f, pv, last), goal)
        assert a.st[:len(persist)] == persist, [v.tag for v in a.st if v not in persist]
        a.drop_n(len(a.st) - len(persist))
        shared = {v.sid for v in persist}  # the next query reads them again
        return a.s, {sid: n for sid, n in a.accesses.items() if sid not in shared}

    # ---- everything else ----
    def generate(self, plans: tuple = (None, None)) -> tuple[Script, tuple]:
        """Emit the verifier; -> (script, read counts of the main part and of the query). With an earlier call's
        counts as `plans`, a value's last read moves it instead of copying it."""
        shape, c = self.shape, self.c
        V.serial = 0
        base = [V(n) for _ in range(shape.queries) for n in reversed(QUERY_ITEMS)]
        items = {n: V(n) for n in SETUP_ITEMS}
        a = Asm(base + [items[n] for n in reversed(SETUP_ITEMS)], plans[0])
        macros = Macros()
        f = Field(a, macros)

        tops = [a.push(self.const_top, V("top0"))]
        t = a.push(ref.to_bytes(c["verkey"]) + ref.sha(self.publics), V("transcript"))

        def absorb(root: V) -> None:
            nonlocal t
            a.roll(t)
            a.roll(root)
            t = a.op("CAT", 2, V("transcript")).top()

        def absorb_top(i: int) -> None:
            top = a.roll(items[f"top{i}"])
            self.size_check(f, top, 32 * shape.top)
            tops.append(top)
            level = []
            for j in range(shape.top // 2):
                a.pick(top)
                level.append(f.raw([64 * j, 64, "SUBSTR", "SHA256"], 1, V("node")))
            while len(level) > 1:
                pairs = []
                for x, y in zip(level[::2], level[1::2]):
                    a.roll(x)
                    a.roll(y)
                    pairs.append(f.raw(["CAT", "SHA256"], 2, V("node")))
                level = pairs
            absorb(level[0])

        def challenge() -> V:
            a.pick(t)
            return f.raw(["SHA256", SPREAD], 1, V("challenge", 1 << 64, True))

        def two_challenges() -> list[V]:
            a.pick(t)
            out = f.raw([OUTPUT2], 1, V("output"))
            a.pick(out)
            first = f.raw([SPREAD], 1, V("challenge", 1 << 64, True))
            a.roll(out)
            return [first, f.raw([24, 24, "SUBSTR", SPREAD], 1, V("challenge", 1 << 64, True))]

        absorb_top(1)
        challenges = two_challenges()
        absorb_top(2)
        challenges.append(challenge())
        absorb_top(3)
        xi = challenge()
        a.pick(xi)
        f.raw([*XI_CHECK, *self.verify("xi")], 1)

        blob = a.roll(items["evals"])
        self.size_check(f, blob, 24 * shape.n_evals)
        a.pick(blob)
        absorb(a.op("SHA256", 1, V("digest")).top())
        vf1, vf2 = two_challenges()
        a.roll(blob)
        evals = []
        for _ in range(shape.n_evals):
            f.raw([PEEL], 1, V("eval", 1 << 64, True), V("evals"))
            evals.append(a.st[-2])
        a.op("DROP", 1)

        left = self.constraints(f, challenges, evals)
        xn = xi
        for _ in range(shape.n_bits):
            xn = f.mul(xn, xn)
        right = evals[c["quotient"][-1]]
        for i in reversed(c["quotient"][:-1]):
            right = f.add(f.mul(right, xn), evals[i])
        self.equal(f, "constraint", left, f.mul(right, f.add(xn, P - 1)))

        # batching: every column's power of vf2, and each opening's evaluations batched
        powers = [1, vf2]
        while len(powers) < len(shape.columns):
            powers.append(f.mul(powers[-1], vf2))
        power_of = dict(zip(shape.columns, powers))
        batched = [f.reduce(f.sum([f.mul(value, power_of[tree, col, dim])
                                   for value, (tree, col, dim, point) in zip(evals, c["evals"]) if point == p]))
                   for p in range(len(shape.points))]
        wn = gl.w(shape.n_bits)
        zero = f.reduce(f.mul(f.sub(0, xi), pow(wn, shape.points[0], P)))
        minus_zeros = [zero]
        for x, y in zip(shape.points, shape.points[1:]):
            zero = f.reduce(f.mul(zero, pow(wn, y - x, P)))
            minus_zeros.append(zero)

        folds = []
        for r in range(len(shape.folds)):
            absorb_top(4 + r)
            folds.append(challenge())
        blob = a.roll(items["final"])
        self.size_check(f, blob, 24 * shape.final)
        a.pick(blob)
        absorb(a.op("SHA256", 1, V("digest")).top())
        a.roll(blob)
        final = f.raw([(shape.final, [PEEL]), "DROP", (shape.final - 1, [APPEND])], 1, V("final"))
        mask = f.raw([pk.LANE_MASK, "DUP", "DUP", "CAT", "CAT",
                      ((shape.final // 2).bit_length() - 1, ["DUP", "CAT"])], 0, V("mask"))

        # proof of work and the queried positions
        nonce = a.roll(items["nonce"])
        self.size_check(f, nonce, 8)
        a.roll(t)
        f.raw(["SHA256", 24, "LEFT", "SWAP", "CAT"], 2, V("seed"))
        f.raw(["DUP", bytes(32), "CAT", "SHA256", *pow_check(shape.pow_bits),
               *self.verify("proof of work", "NUMEQUAL")], 1, V("seed"))
        n_words = -(-shape.queries * shape.domains[0] // ref.QUERY_BITS_PER_WORD)
        output: list = ["SHA256"]
        for j in range(1, -(-n_words // 4)):
            output += ["DUP", 32, "LEFT", j.to_bytes(4, "little"), "CAT", "SHA256", "CAT"]
        drawn = f.raw(output, 1, V("drawn"))
        a.push(0)
        for i in reversed(range(n_words)):
            f.raw([63, "LSHIFT", "OVER", 8 * i, 8, "SUBSTR", (1 << 63) - 1, "AND", "ADD"], 2, drawn, V("bits"))
        bits = f.raw(["SWAP", "DROP"], 2, V("bits"))

        pv = {"tops": tops, "minus_zeros": minus_zeros, "vf1": vf1, "power_of": power_of, "batched": batched,
              "folds": folds, "final": final, "mask": mask}
        for v in tops + minus_zeros + powers[1:] + batched + folds + [vf1, final, mask]:
            a.access(v)  # the queries read it, so no earlier read may consume it
        persist = list(a.st[len(base):])
        a.active = False
        body, reads = self.query(macros, persist, pv, plans[1])
        for _ in range(shape.queries):
            f.raw(["DUP", shape.domains[0], "RSHIFT", "SWAP", (1 << shape.domains[0]) - 1, "AND", 0, "ADD"], 1, bits,
                  V("pos"))
            f.raw([("query", body)], 1)
            del a.st[-len(persist) - len(QUERY_ITEMS):-len(persist)]
        assert a.st == persist
        a.drop_n(len(persist))
        a.push(1, V("ok"))
        return macros.declarations().extend(a.s), (a.accesses, reads)


def generate_script(gen: Gen) -> bytes:
    return bytes(gen.generate(gen.generate()[1])[0].code)


def build_witness(circuit: dict, data: bytes) -> list[bytes]:
    """The witness stack, bottom first, for any well-formed proof file: the last query's items deepest."""
    shape = ref.Shape(circuit)
    proof = ref.split(data, shape)
    trees = proof["trees"]
    positions = ref.replay(shape, proof, [ref.top_root(t["top"]) for t in trees])[3]
    stack = []
    for q in reversed(range(shape.queries)):
        for i in reversed(TREES):
            row = trees[i]["rows"][q]
            if i > 4:  # without the element the script computes
                at = 24 * (positions[q] % (1 << shape.domains[i - 4]) >> shape.domains[i - 3])
                row = row[:at] + row[at + 24:]
            stack += [row, trees[i]["paths"][q]]
    setup = {f"top{i}": trees[i]["top"] for i in TREES} | {k: proof[k] for k in ("evals", "final", "nonce")}
    return stack + [setup[n] for n in reversed(SETUP_ITEMS)]
