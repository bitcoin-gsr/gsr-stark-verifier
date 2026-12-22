"""Emit packed Goldilocks arithmetic onto an `Asm`, tracking lane bounds and reducing only when needed.

A constant is an int (base field). `Macros` collects the script's macro declarations in order of first use; a body may
call macros declared before it.
"""
import packed as pk
from goldilocks import P
from script import Asm, Script, V, assemble, sparse_int

ADD_LIMIT = 1 << (pk.BARRETT_BITS - 2)
SCALAR_PRODUCT = 1 << pk.BARRETT_BITS
SUBTRACT = [(f"sub{shift}", P << shift) for shift in (2, 12, 74)]  # y <= K: x - y as x + K - y


class Macros:
    def __init__(self) -> None:
        self.bodies: dict[str, Script] = {}

    def assemble(self, ops: list) -> Script:
        """Like script.assemble; a tuple (name, body) is a call, and (n, ops) with an int n repeats ops n times."""
        s = Script()
        for o in ops:
            if isinstance(o, tuple) and isinstance(o[0], int):
                for _ in range(o[0]):
                    s.extend(self.assemble(o[1]))
            elif isinstance(o, tuple):
                name, body = o
                if name not in self.bodies:
                    self.bodies[name] = body if isinstance(body, Script) else self.assemble(body)
                s.callmacro(list(self.bodies).index(name))
            elif isinstance(o, int):
                s.extend(sparse_int(o))
            else:
                s.extend(assemble([o]))
        return s

    def declarations(self) -> Script:
        s = Script()
        for body in self.bodies.values():
            s.macro(bytes(body.code))
        return s


def bound(x) -> int:
    return x.bound if isinstance(x, V) else x + 1


def is_ext(x) -> bool:
    return isinstance(x, V) and x.ext


class Field:
    """Operands stay on the stack: the last read of a value moves it (see Asm.pick)."""

    def __init__(self, a: Asm, macros: Macros) -> None:
        self.a, self.macros = a, macros

    def raw(self, ops: list, pops: int, *out: V) -> V:
        self.a.raw(self.macros.assemble(ops), pops, *out)
        return self.a.top()

    def fetch(self, x) -> V:
        return self.a.pick(x) if isinstance(x, V) else self.a.push(x % P, V("c", x % P + 1))

    def reduce_top(self) -> V:
        t = self.a.top()
        if t.ext:
            assert t.bound <= 1 << pk.BARRETT_BITS, t.bound.bit_length()
            return self.raw([pk.BARRETT], 1, V("r", pk.REDUCED, True))
        return self.raw([pk.MOD], 1, V("r", P))

    def reduced_bound(self, x) -> int:
        return (pk.REDUCED if is_ext(x) else P) if isinstance(x, V) else bound(x)

    def operand(self, x, limit: int = ADD_LIMIT) -> V:
        v = self.fetch(x)
        return self.reduce_top() if v.bound > limit else v

    def reduce(self, x: V) -> V:
        return self.operand(x, self.reduced_bound(x))

    def canon(self, x: V) -> V:
        """Every lane fully reduced."""
        assert self.reduce(x).ext
        return self.raw([pk.CANON], 1, V("canon", P, True))

    def nearer_first(self, x, y) -> tuple:
        """Operands of a commutative operation, the one nearer the top first."""
        if isinstance(x, V) and isinstance(y, V) and self.a.depth(y) < self.a.depth(x):
            return y, x
        return x, y

    def add(self, x, y) -> V:
        x, y = self.nearer_first(x, y)
        a, b = self.operand(x), self.operand(y)
        return self.a.op("ADD", 2, V("+", a.bound + b.bound, a.ext or b.ext)).top()

    def sum(self, items: list[V]) -> V:
        """Sum of `items`, which must be the top stack values. The generator's first pass only counts reads and leaves
        copies on the stack, which can sit between them; the final pass checks that they do not."""
        if self.a.plan is not None:
            assert all(x is y for x, y in zip(self.a.st[-len(items):], items, strict=True)), "operands not on top"
        b = sum(v.bound for v in items)
        assert b <= 1 << pk.BARRETT_BITS, b.bit_length()
        return self.a.add_n(len(items), V("sum", b, any(v.ext for v in items)))

    def sub(self, x, y) -> V:
        """x - y: an extension element, even from two scalars."""
        b = self.operand(y, SUBTRACT[-1][1])
        a = self.operand(x)
        name, k = next((name, k) for name, k in SUBTRACT if b.bound <= k)
        return self.raw([(name, [pk.pack([k] * pk.LANES), "ADD", "SWAP", "SUB"])], 2, V("-", a.bound + k, True))

    def mul(self, x, y) -> V:
        x, y = self.nearer_first(x, y)
        ext = is_ext(x) and is_ext(y)
        bx, by = bound(x), bound(y)
        while bx * by > (pk.EXT_PRODUCT if ext else SCALAR_PRODUCT):
            if bx >= by:
                bx = self.reduced_bound(x)
            else:
                by = self.reduced_bound(y)
        a, b = self.operand(x, bx), self.operand(y, by)
        if ext:
            return self.raw([pk.EXT_MUL], 2, V("*", pk.REDUCED, True))
        return self.a.op("MUL", 2, V("*s", a.bound * b.bound, a.ext or b.ext)).top()
