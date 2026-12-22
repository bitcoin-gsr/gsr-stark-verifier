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
        self.ids: dict[str, int] = {}
        self.bodies: list[Script] = []

    def assemble(self, ops: list) -> Script:
        """Like script.assemble; a tuple (name, body) is a call, and (n, ops) with an int n repeats ops n times."""
        s = Script()
        for o in ops:
            if isinstance(o, tuple) and isinstance(o[0], int):
                for _ in range(o[0]):
                    s.extend(self.assemble(o[1]))
            elif isinstance(o, tuple):
                s.callmacro(self.declare(*o))
            elif isinstance(o, int):
                s.extend(sparse_int(o))
            else:
                s.extend(assemble([o]))
        return s

    def declare(self, name: str, body: "list | Script") -> int:
        if name not in self.ids:
            code = body if isinstance(body, Script) else self.assemble(body)
            self.ids[name] = len(self.bodies)
            self.bodies.append(code)
        return self.ids[name]

    def declarations(self) -> Script:
        s = Script()
        for body in self.bodies:
            s.macro(bytes(body.code))
        return s


def bound(x) -> int:
    return x.bound if isinstance(x, V) else x + 1


def is_ext(x) -> bool:
    return isinstance(x, V) and x.ext


class Field:
    def __init__(self, a: Asm, macros: Macros) -> None:
        self.a, self.macros = a, macros

    def fn(self, name: str, ops: list, pops: int, *out: V) -> V:
        self.a.call(self.macros.declare(name, ops), pops, *out)
        return self.a.top()

    def raw(self, ops: list, pops: int, *out: V, reads: int = 0) -> V:
        self.a.raw(self.macros.assemble(ops), pops, *out, reads=reads)
        return self.a.top()

    def fetch(self, x, consume: bool = False) -> V:
        return self.a.fetch(x, consume) if isinstance(x, V) else self.a.push(x % P, V("c", x % P + 1))

    def reduce_top(self) -> V:
        t = self.a.top()
        if t.ext:
            assert t.bound <= 1 << pk.BARRETT_BITS, t.bound.bit_length()
            return self.fn("barrett", pk.barrett_ops(), 1, V("r", pk.REDUCED, True))
        return self.fn("mod", [P, "MOD"], 1, V("r", P))

    def reduced_bound(self, x) -> int:
        return (pk.REDUCED if is_ext(x) else P) if isinstance(x, V) else bound(x)

    def reduce(self, x: V, consume: bool = True) -> V:
        self.fetch(x, consume)
        if self.a.top().bound > self.reduced_bound(x):
            self.reduce_top()
        return self.a.top()

    def canon(self, x: V, consume: bool = True) -> V:
        """Every lane fully reduced."""
        v = self.reduce(x, consume)
        assert v.ext
        return self.fn("canon", pk.canon_ops(), 1, V("canon", P, True))

    def nearer_first(self, x, y, cx: bool, cy: bool) -> tuple:
        """Operands of a commutative operation, the one nearer the top first."""
        if isinstance(x, V) and isinstance(y, V) and x is not y and self.a.depth(y) < self.a.depth(x):
            return y, x, cy, cx
        return x, y, cx, cy

    def operand(self, x, consume: bool, limit: int = ADD_LIMIT) -> V:
        v = self.fetch(x, consume)
        return self.reduce_top() if v.bound > limit else v

    def add(self, x, y, cx: bool = False, cy: bool = False) -> V:
        x, y, cx, cy = self.nearer_first(x, y, cx, cy)
        a, b = self.operand(x, cx), self.operand(y, cy)
        return self.a.op("ADD", 2, V("+", a.bound + b.bound, a.ext or b.ext)).top()

    def sum(self, items: list[V]) -> V:
        """Sum of the top `len(items)` stack values, in order."""
        if len(items) == 1:
            return items[0]
        b = sum(v.bound for v in items)
        assert b <= 1 << pk.BARRETT_BITS, b.bit_length()
        return self.a.add_n(len(items), V("sum", b, any(v.ext for v in items)))

    def sub(self, x, y, cx: bool = False, cy: bool = False) -> V:
        """x - y: an extension element, even from two scalars."""
        b = self.operand(y, cy, SUBTRACT[-1][1])
        a = self.operand(x, cx)
        name, k = next((name, k) for name, k in SUBTRACT if b.bound <= k)
        return self.fn(name, [pk.pack([k] * pk.LANES), "ADD", "SWAP", "SUB"], 2, V("-", a.bound + k, True))

    def mul(self, x, y, cx: bool = False, cy: bool = False) -> V:
        x, y, cx, cy = self.nearer_first(x, y, cx, cy)
        ext = is_ext(x) and is_ext(y)
        bx, by, rx, ry = bound(x), bound(y), False, False
        while bx * by > (pk.EXT_PRODUCT if ext else SCALAR_PRODUCT):
            if bx >= by:
                assert isinstance(x, V) and not rx
                rx, bx = True, self.reduced_bound(x)
            else:
                assert isinstance(y, V) and not ry
                ry, by = True, self.reduced_bound(y)
        a = self.fetch(x, cx)
        if rx:
            a = self.reduce_top()
        b = self.fetch(y, cy)
        if ry:
            b = self.reduce_top()
        if ext:
            return self.fn("mul", pk.ext_mul_ops(), 2, V("*", pk.REDUCED, True))
        return self.a.op("MUL", 2, V("*s", a.bound * b.bound, a.ext or b.ext)).top()
