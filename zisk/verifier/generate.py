"""Generate the Tapleaf 0xC2 verifier for ZisK's last proof under SHA-256 (see reference.py).

The script is specialized to one circuit (fixtures/circuit.json: the geometry, the constraints and the verification
key with its tree's top nodes) and to one statement, the proof's 68 public values. The rest of the proof is witness.

Everything that does not depend on a query is computed once and stays on the stack for the query macro, which runs
once per query. DEEP is checked without a division: with d_o = x - xi * w^o over the openings o and Z their product,
f_0(x) * Z = sum over o of vf1^(last - o) * (Z / d_o) * (the opening's batched columns - its batched values).
"""
import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[2] / "verifier"))

import goldilocks as gl  # noqa: E402
import packed as pk  # noqa: E402
import reference as ref  # noqa: E402
from field import Field, Macros  # noqa: E402
from goldilocks import P  # noqa: E402
from script import Asm, Script, V  # noqa: E402

SPREAD = ("spread", pk.spread_ops())
BIG = 1 << 16  # SUBSTR to the end of any item here
E = pk.ELEMENT
MOD = ("mod", [P, "MOD"])
SQUARE = ("square", ["DUP", "MUL", MOD])
# (w pos -- w^pos), pos of 23 bits, low bit first
POWER_STEP = ("power step", ["DUP", 1, "AND", 0, "ADD", "IF", "ROT", 2, "PICK", "MUL", MOD, "ROT", "ROT", "ENDIF",
                             "SWAP", SQUARE, "SWAP", "2DIV"])
# (path index node -- path's rest, index / 2, parent)
MERKLE_STEP = ("merkle step", [2, "PICK", 32, "LEFT", 2, "PICK", 1, "AND", 0, "ADD", "IF", "SWAP", "ENDIF", "CAT",
                               "SHA256", "ROT", 32, BIG, "SUBSTR", "ROT", "2DIV", "ROT"])
# (bytes -- the first element packed, the other bytes)
PEEL = ("peel", ["DUP", 24, "LEFT", SPREAD, "SWAP", 24, BIG, "SUBSTR"])
# (elements at 60 bytes each, bytes -- one element more, the other bytes)
WIDE_PEEL = ("wide peel", ["DUP", 8, "LEFT", bytes(12), "CAT", "OVER", 8, 8, "SUBSTR", "CAT", bytes(12), "CAT", "OVER",
                           16, 8, "SUBSTR", "CAT", bytes(12), "CAT", "ROT", "SWAP", "CAT", "SWAP", 24, BIG, "SUBSTR"])
# (transcript -- its first 64 bytes of output)
OUTPUT2 = ("output", ["SHA256", "DUP", (1).to_bytes(4, "little"), "CAT", "SHA256", "CAT"])
SETUP_ITEMS = ["top1", "top2", "top3", "evals", "top4", "top5", "top6", "final", "nonce"]
TREES = range(7)


class Gen:
    def __init__(self, circuit: dict, publics: bytes, const_top: bytes, disabled: frozenset[str] = frozenset()) -> None:
        """`disabled`: labels of checks whose VERIFY becomes DROP. Tests use it to show which check refuses a bad
        witness; the verifier itself disables nothing."""
        self.c, self.shape, self.publics, self.const_top = circuit, ref.Shape(circuit), publics, const_top
        assert ref.top_root(const_top) == ref.to_bytes(circuit["verkey"])
        self.disabled, self.labels = disabled, set()

    def verify(self, label: str, op: str = "") -> list:
        self.labels.add(label)
        if label in self.disabled:
            return [op, "DROP"] if op else ["DROP"]
        return [op + "VERIFY"]

    def size_check(self, f: Field, v: V, n: int) -> None:
        f.a.roll(v)
        f.raw(["SIZE", n, *self.verify("size " + v.tag, "NUMEQUAL")], 0, reads=1)

    def equal(self, f: Field, label: str, x: V, y: V) -> None:
        """x = y as extension elements."""
        f.canon(y)
        f.canon(x)
        f.a.raw(f.macros.assemble(self.verify(label, "NUMEQUAL")), 2)

    # ---- the constraints at xi ----
    def constraints(self, f: Field, challenges: list[V], evals: list[V]) -> V:
        publics = ref.words(self.publics)
        tmp: dict = {}

        def operand(kind: str, i: int):
            return (tmp[i] if kind == "tmp" else evals[i] if kind == "eval" else challenges[i] if kind == "challenge"
                    else publics[i] if kind == "public" else i)

        *code, (_, _, value, _) = self.c["constraints"]
        for op, dest, a, b in code:
            x, y = operand(*a), operand(*b)
            if isinstance(x, int) and isinstance(y, int):
                tmp[dest] = {"add": x + y, "sub": x - y, "mul": x * y}[op] % P
            elif op == "add":
                tmp[dest] = y if x == 0 else x if y == 0 else f.add(x, y)
            elif op == "sub":
                tmp[dest] = x if y == 0 else f.sub(x, y)
            else:
                tmp[dest] = 0 if 0 in (x, y) else y if x == 1 else x if y == 1 else f.mul(x, y)
        return operand(*value)

    # ---- one query ----
    def merkle(self, f: Field, tag: str, row: V, path: V, pos: V, domain: int, levels: int, top: V) -> None:
        a = f.a
        self.size_check(f, path, 32 * levels)
        a.pick(pos)
        if domain < self.shape.domains[0]:
            f.raw([(1 << domain) - 1, "AND"], 1, V("index"))
        a.pick(row)
        f.raw(["SHA256", (levels, [MERKLE_STEP])], 3, V("rest"), V("index"), V("node"))
        a.pick(top)
        f.raw(["ROT", 32, "MUL", 32, "SUBSTR", *self.verify("merkle " + tag, "EQUAL"), "DROP"], 4)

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

    def opening_weights(self, f: Field, pv: dict, x: V) -> tuple[V, list[V]]:
        """Z(x) and, for each opening o, vf1^(last - o) * Z(x) / d_o."""
        minus, last = pv["minus_zeros"], len(self.shape.points) - 1
        before: list = [None, f.add(minus[0], x)]
        for o in range(1, last):
            before.append(f.mul(before[-1], f.add(minus[o], x)))
        z = f.mul(before[last], f.add(minus[last], x))
        weights: list = [None] * (last + 1)
        weights[last] = before[last]
        after = f.mul(f.add(minus[last], x), pv["vf1"])
        for o in reversed(range(last)):
            weights[o] = f.mul(before[o], after) if o else after
            if o:
                after = f.mul(f.mul(after, f.add(minus[o], x)), pv["vf1"])
        return z, weights

    def deep(self, f: Field, pv: dict, rows: list[V], x: V, value: V) -> None:
        """The first fold's queried element is f_0(x)."""
        a = f.a
        z, weights = self.opening_weights(f, pv, x)
        acc = f.mul(value, z)
        for g, weight in zip(pv["batched"], weights):
            acc = f.add(acc, f.mul(g, weight))
        # Columns opened at the same points share the points' summed weights. Long runs of points recur.
        blocks: dict[tuple, V] = {}
        for lo, hi in ((25, 56), (0, 25)):
            total = weights[lo]
            for o in range(lo + 1, hi):
                total = f.add(total, weights[o])
            blocks[tuple(range(lo, hi))] = total
        right = None
        for points, cols in self.classes.items():
            left, terms = set(points), []
            for block, total in blocks.items():
                if left >= set(block):
                    left -= set(block)
                    terms.append(total)
            terms += [weights[o] for o in sorted(left, reverse=True)]
            batch = None
            for tree, col, dim, order in cols:
                a.pick(rows[tree])
                v = f.raw([8 * col, 8 * dim, "SUBSTR", *([SPREAD] if dim == 3 else [])], 1, V("v", 1 << 64, dim == 3))
                if order:
                    v = f.mul(v, pv["powers"][order])
                batch = v if batch is None else f.add(batch, v)
            total = terms[0]
            for t in terms[1:]:
                total = f.add(total, t)
            term = f.mul(batch, total)
            right = term if right is None else f.add(right, term)
        self.equal(f, "deep", acc, right)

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
            f.raw(["DUP", n * E, "LEFT", "SWAP", n * E, BIG, "SUBSTR"], 1, V("low"), V("high"))
            a.pick(x)
            f.raw(["MUL", "ADD", "DUP", 64, "RSHIFT"], 3, V("sum"), V("shifted"))
            a.pick(pv["mask"])
            poly = f.raw([n * E, "LEFT", ("wide reduce", pk.masked_barrett_ops())], 3, V("poly"))
        return a.relabel(V("final", pk.REDUCED, True))

    def query(self, macros: Macros, persist: list[V], pv: dict, plan: dict | None) -> tuple[Script, dict]:
        shape = self.shape
        items = {n: V(n) for n in self.query_items}
        pos = V("pos", 1 << shape.domains[0])
        a = Asm([items[n] for n in reversed(self.query_items)] + persist + [pos], plan)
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

        rows = []
        for i in range(4):
            row = items[f"row{i}"]
            self.size_check(f, row, 8 * shape.widths[i])
            self.merkle(f, str(i), row, items[f"path{i}"], pos, base, shape.levels[0], pv["tops"][i])
            rows.append(row)

        goal = None
        for r, k in enumerate(shape.folds):
            tag, below = str(4 + r), shape.domains[r + 1]
            a.pick(pos)
            quot = f.raw([below, "RSHIFT", *([(1 << k) - 1, "AND"] if r else [])], 1, V("quot"))
            row = items[f"row{4 + r}"]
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
                row = f.raw([("words", pk.words_ops()), "CAT", "SWAP", "CAT"], 3, V("row"))
            self.merkle(f, tag, row, items[f"path{4 + r}"], pos, below, shape.levels[r + 1], pv["tops"][4 + r])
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
        order: dict = {}
        points: dict = {}
        for tree, col, dim, point in c["evals"]:
            order.setdefault((tree, col, dim), len(order))
            points.setdefault((tree, col, dim), []).append(point)
        self.classes: dict[tuple, list] = {}
        for (tree, col, dim), at in points.items():
            self.classes.setdefault(tuple(at), []).append((tree, col, dim, order[tree, col, dim]))
        self.query_items = [n for i in TREES for n in (f"path{i}", f"row{i}")]
        queries = [[V(f"q{q} {n}") for n in self.query_items] for q in range(shape.queries)]
        base = [v for q in reversed(queries) for v in reversed(q)]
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
            return f.raw(["SHA256", 24, "LEFT", SPREAD], 1, V("challenge", 1 << 64, True))

        def two_challenges() -> list[V]:
            a.pick(t)
            out = f.raw([OUTPUT2], 1, V("output"))
            a.pick(out)
            first = f.raw([24, "LEFT", SPREAD], 1, V("challenge", 1 << 64, True))
            a.roll(out)
            return [first, f.raw([24, 24, "SUBSTR", SPREAD], 1, V("challenge", 1 << 64, True))]

        absorb_top(1)
        challenges = two_challenges()
        absorb_top(2)
        challenges.append(challenge())
        absorb_top(3)
        xi = challenge()
        f.canon(xi, consume=False)
        f.raw([pk.W, "RSHIFT", *self.verify("xi")], 1)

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

        # batching: powers of vf2, and each opening's evaluations batched
        powers: list = [None, vf2]
        for _ in range(2, len(order)):
            powers.append(f.mul(powers[-1], vf2))
        sums: list = [None] * len(shape.points)
        for i, (tree, col, dim, point) in enumerate(c["evals"]):
            k = order[tree, col, dim]
            term = f.mul(evals[i], powers[k]) if k else evals[i]
            sums[point] = term if sums[point] is None else f.add(sums[point], term)
        batched = [f.reduce(s) for s in sums]
        wn = gl.w(shape.n_bits)
        zero = f.reduce(f.mul(f.sub(a.push(0, V("zero", 1)), xi), pow(wn, shape.points[0], P)))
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
        a.push(b"", V("final"))
        a.roll(blob)
        final = f.raw([(shape.final, [WIDE_PEEL]), "DROP"], 2, V("final"))
        mask = f.raw([pk.LANE_MASK, "DUP", "DUP", "CAT", "CAT",
                      ((shape.final // 2).bit_length() - 1, ["DUP", "CAT"])], 0, V("mask"))

        # proof of work and the queried positions
        nonce = a.roll(items["nonce"])
        self.size_check(f, nonce, 8)
        a.roll(t)
        f.raw(["SHA256", 24, "LEFT", "SWAP", "CAT"], 2, V("seed"))
        f.raw(["DUP", bytes(32), "CAT", "SHA256", 8, "LEFT", 64 - shape.pow_bits, "RSHIFT", 0,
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

        pv = {"tops": tops, "minus_zeros": minus_zeros, "vf1": vf1, "powers": powers, "batched": batched,
              "folds": folds, "final": final, "mask": mask}
        for v in tops + minus_zeros + powers[1:] + batched + folds + [vf1, final, mask]:
            a.access(v)  # the queries read it, so no earlier read may consume it
        persist = list(a.st[len(base):])
        a.active = False
        body, reads = self.query(macros, persist, pv, plans[1])
        for q in queries:
            f.raw(["DUP", shape.domains[0], "RSHIFT", "SWAP", (1 << shape.domains[0]) - 1, "AND", 0, "ADD"], 1, bits,
                  V("pos"))
            a.call(macros.declare("query", body), 1)
            below = len(a.st) - len(persist)
            assert a.st[below - len(q):below] == list(reversed(q))
            del a.st[below - len(q):below]
        assert a.st == persist
        a.drop_n(len(persist))
        a.push(1, V("ok"))
        self.macros = macros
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
        items = {}
        for i in TREES:
            row = trees[i]["rows"][q]
            if i > 4:
                at = 24 * (positions[q] >> shape.domains[i - 3] & (1 << shape.folds[i - 4]) - 1)
                row = row[:at] + row[at + 24:]
            items[f"row{i}"], items[f"path{i}"] = row, trees[i]["paths"][q]
        stack += [items[n] for i in reversed(TREES) for n in (f"row{i}", f"path{i}")]
    setup = {f"top{i}": trees[i]["top"] for i in TREES} | {k: proof[k] for k in ("evals", "final", "nonce")}
    return stack + [setup[n] for n in reversed(SETUP_ITEMS)]
