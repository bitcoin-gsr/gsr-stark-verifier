"""Emit packed BabyBear arithmetic onto an `Asm`, tracking lane bounds and inserting reductions only when needed."""
import packed as pk
from babybear import P
from script import Asm, V, sparse_int

FN_MUL, FN_CANON, FN_SPREAD, FN_BARRETT = 0, 1, 2, 3  # macro indexes, in declaration order
FN_SUB, FN_SUB2 = (4, P << 6), (5, P << 46)  # subtraction macros: index, and the multiple of P added to every lane
ADD_LIMIT = 1 << 76
PRODUCT_LIMIT = 1 << 74


def norm(c):
    """Constants: int = base field, tuple = extension; an extension constant with zero upper lanes becomes an int."""
    if isinstance(c, tuple):
        c = tuple(x % P for x in c)
        return c[0] if not any(c[1:]) else c
    return c % P


def lanes(c) -> list[int]:
    return list(c) if isinstance(c, tuple) else [c, 0, 0, 0]


def bound(x) -> int:
    if isinstance(x, V):
        return x.bound
    return max(lanes(x)) + 1


def is_ext(x) -> bool:
    return x.ext if isinstance(x, V) else isinstance(x, tuple)


class Field:
    def __init__(self, a: Asm, used: dict) -> None:
        self.a, self.used = a, used

    def fn(self, fid: int, ops: list, pops: int, out: V) -> V:
        self.used[fid] = ops
        self.a.call(fid, pops, out)
        return out

    def const(self, c) -> V:
        c = norm(c)
        return self.a.raw(sparse_int(pk.pack(lanes(c))), 0, V("c", bound(c), is_ext(c))).top()

    def fetch(self, x, consume: bool = False) -> V:
        return self.a.fetch(x, consume) if isinstance(x, V) else self.const(x)

    def reduce_top(self) -> V:
        t = self.a.top()
        if t.ext:
            assert t.bound <= 1 << pk.BARRETT_BITS, t.bound
            return self.fn(FN_BARRETT, pk.barrett_ops(), 1, V("r", pk.REDUCED, True))
        self.a.push(P)
        return self.a.op("MOD", 2, V("r", P, False)).top()

    def reduced_bound(self, x) -> int:
        return (pk.REDUCED if is_ext(x) else P) if isinstance(x, V) else bound(x)

    def operand(self, x, consume: bool, limit: int) -> V:
        v = self.fetch(x, consume)
        if v.bound > limit:
            self.reduce_top()
        return self.a.top()

    def reduce(self, x: V, consume: bool = True) -> V:
        self.fetch(x, consume)
        if self.a.top().bound > (pk.REDUCED if x.ext else P):
            self.reduce_top()
        return self.a.top()

    def canon(self, x: V, consume: bool = True) -> V:
        """Canonical (fully reduced, minimally encoded) value."""
        v = self.reduce(x, consume)
        if v.ext:
            return self.fn(FN_CANON, pk.canon_ops(), 1, V("canon", P, True))
        if v.bound > P:
            self.reduce_top()
        return self.a.top()

    def nearer_first(self, x, y, cx: bool, cy: bool) -> tuple:
        """Operands of a commutative operation, the one nearer the top first."""
        if isinstance(x, V) and isinstance(y, V) and x is not y and self.a.depth(y) < self.a.depth(x):
            return y, x, cy, cx
        return x, y, cx, cy

    def add(self, x, y, cx: bool = False, cy: bool = False) -> V:
        x, y, cx, cy = self.nearer_first(x, y, cx, cy)
        a = self.operand(x, cx, ADD_LIMIT)
        b = self.operand(y, cy, ADD_LIMIT)
        return self.a.op("ADD", 2, V("+", a.bound + b.bound, a.ext or b.ext)).top()

    def sum(self, items: list[V]) -> V:
        """Sum of the top `len(items)` stack values (already fetched, in order)."""
        n = len(items)
        if n == 1:
            return items[0]
        b = sum(v.bound for v in items)
        assert b < 1 << 78, b.bit_length()
        self.a.s.add_n(n)
        del self.a.st[-n:]
        out = V("sum", b, any(v.ext for v in items))
        self.a.st.append(out)
        return out

    def neg_const(self, c):
        return norm(tuple((P - v) % P for v in lanes(c)))

    def sub(self, x, y, cx: bool = False, cy: bool = False) -> V:
        if not isinstance(y, V):
            return self.add(x, self.neg_const(y), cx) if norm(y) else self.fetch(x, cx)
        b = self.operand(y, cy, ADD_LIMIT)
        a = self.operand(x, cx, ADD_LIMIT)
        fid, k = FN_SUB if b.bound <= FN_SUB[1] else FN_SUB2
        assert b.bound <= k
        return self.fn(fid, [pk.pack([k] * 4), "ADD", "SWAP", "SUB"], 2, V("-", a.bound + k, True))

    def mul(self, x, y, cx: bool = False, cy: bool = False) -> V:
        x, y, cx, cy = self.nearer_first(x, y, cx, cy)
        ext = is_ext(x) and is_ext(y)
        bx, by = bound(x), bound(y)
        rx = ry = False
        while bx * by >= (pk.EXT_PRODUCT if ext else PRODUCT_LIMIT):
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
            return self.fn(FN_MUL, pk.ext_mul_ops(), 2, V("*", pk.REDUCED, True))
        return self.a.op("MUL", 2, V("*s", a.bound * b.bound, a.ext or b.ext)).top()
