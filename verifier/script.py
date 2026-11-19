"""Tapleaf 0xC2 assembler with a symbolic stack model.

`Script` is a byte buffer with minimal pushes. `Asm` emits into a `Script` while tracking a list of symbolic values
(`V`) that mirrors the real stack, so every PICK/ROLL depth is computed from the model instead of written by hand.
"""

OPS = {
    "0": 0x00, "IF": 0x63, "NOTIF": 0x64, "ELSE": 0x67, "ENDIF": 0x68, "VERIFY": 0x69,
    "TOALTSTACK": 0x6B, "FROMALTSTACK": 0x6C, "2DROP": 0x6D, "2DUP": 0x6E, "DROP": 0x75, "DUP": 0x76, "NIP": 0x77,
    "OVER": 0x78, "PICK": 0x79, "ROLL": 0x7A, "ROT": 0x7B, "SWAP": 0x7C, "CAT": 0x7E, "SUBSTR": 0x7F,
    "LEFT": 0x80, "SIZE": 0x82, "AND": 0x84, "OR": 0x85, "XOR": 0x86, "EQUAL": 0x87, "EQUALVERIFY": 0x88,
    "2DIV": 0x8E, "ADD": 0x93, "SUB": 0x94, "MUL": 0x95, "MOD": 0x97, "LSHIFT": 0x98, "RSHIFT": 0x99,
    "NUMEQUAL": 0x9C, "NUMEQUALVERIFY": 0x9D, "SHA256": 0xA8,
    # Reusable macros draft: declarations open the script; a reference is OP_CALLMACRO <CompactSize index>.
    "MACRO": 0xD0, "CALLMACRO": 0xD1,
}


def compact(n: int) -> bytes:
    """Canonical CompactSize."""
    if n < 253:
        return bytes([n])
    if n <= 0xFFFF:
        return b"\xfd" + n.to_bytes(2, "little")
    if n <= 0xFFFFFFFF:
        return b"\xfe" + n.to_bytes(4, "little")
    return b"\xff" + n.to_bytes(8, "little")


def instruction_length(code: bytes, i: int) -> int:
    op = code[i]
    if op == OPS["CALLMACRO"]:
        assert code[i + 1] < 253
        return 2
    if 1 <= op <= 75:
        return 1 + op
    if op in (0x4C, 0x4D, 0x4E):
        width = {0x4C: 1, 0x4D: 2, 0x4E: 4}[op]
        return 1 + width + int.from_bytes(code[i + 1:i + 1 + width], "little")
    return 1


def renumber_calls(code: bytes, index: dict[int, int]) -> bytes:
    """Rewrite every `OP_CALLMACRO <id>` (emitted with the function id) to `OP_CALLMACRO <index[id]>`. Ids and
    indexes are below 253, so every reference keeps its length."""
    out, i = bytearray(code), 0
    while i < len(code):
        if code[i] == OPS["CALLMACRO"]:
            assert index[code[i + 1]] < 253
            out[i + 1] = index[code[i + 1]]
        i += instruction_length(code, i)
    return bytes(out)


def num(n: int) -> bytes:
    """Unsigned little-endian encoding without high-order zero bytes, as BIP 441 arithmetic produces."""
    assert n >= 0
    return n.to_bytes((n.bit_length() + 7) // 8, "little")


class Script:
    def __init__(self) -> None:
        self.code = bytearray()

    def op(self, *names: str) -> "Script":
        for name in names:
            self.code.append(OPS[name])
        return self

    def data(self, value: bytes) -> "Script":
        """Minimal push: empty and 1..16 use their dedicated opcodes. The single byte 0x81 would need OP_1NEGATE,
        which is OP_SUCCESS in leaf 0xC2, so it is built as 0x80 + 1."""
        n = len(value)
        if n == 0:
            self.code.append(0x00)
            return self
        if n == 1 and 1 <= value[0] <= 16:
            self.code.append(0x50 + value[0])
            return self
        if value == b"\x81":
            self.code += bytes([0x01, 0x80, 0x51, OPS["ADD"]])
            return self
        if n <= 75:
            self.code += bytes([n])
        elif n <= 0xFF:
            self.code += bytes([0x4C, n])
        elif n <= 0xFFFF:
            self.code += bytes([0x4D]) + n.to_bytes(2, "little")
        else:
            self.code += bytes([0x4E]) + n.to_bytes(4, "little")
        self.code += value
        return self

    def int(self, n: int) -> "Script":
        if n == 0:
            self.code.append(0x00)
        elif n <= 16:
            self.code.append(0x50 + n)
        else:
            self.data(num(n))
        return self

    def macro(self, body: bytes) -> "Script":
        """A declaration: OP_MACRO CompactSize(len) body. Declarations must precede everything else."""
        self.code += bytes([OPS["MACRO"]]) + compact(len(body)) + body
        return self

    def callmacro(self, index: int) -> "Script":
        self.code += bytes([OPS["CALLMACRO"]]) + compact(index)
        return self

    def drop_n(self, n: int) -> "Script":
        """Drop the top n values."""
        self.code += bytes([OPS["2DROP"]]) * (n // 2) + bytes([OPS["DROP"]]) * (n % 2)
        return self

    def add_n(self, n: int) -> "Script":
        """Sum of the top n values."""
        assert n >= 1
        self.code += bytes([OPS["ADD"]]) * (n - 1)
        return self

    def extend(self, other: "Script") -> "Script":
        self.code += other.code
        return self


def assemble(ops: list) -> Script:
    """Ints become minimal pushes, bytes become data pushes, strings become opcodes."""
    s = Script()
    for o in ops:
        if isinstance(o, str):
            s.op(o)
        elif isinstance(o, int):
            s.int(o)
        else:
            s.data(bytes(o))
    return s


class V:
    """A symbolic stack value. `bound` is an exclusive upper bound on every 96-bit lane (or on the scalar)."""

    __slots__ = ("tag", "bound", "ext", "sid")
    serial = 0

    def __init__(self, tag: str = "", bound: int = 0, ext: bool = False) -> None:
        self.tag, self.bound, self.ext = tag, bound, ext
        self.sid = V.serial
        V.serial += 1

    def __repr__(self) -> str:
        return f"<{self.tag}>"


class Asm:
    """Emits Script while tracking the symbolic stack (top = last)."""

    def __init__(self, stack: list[V] | None = None, plan: dict[int, int] | None = None) -> None:
        self.s = Script()
        self.st: list[V] = list(stack or [])
        # Liveness: `accesses` counts picks and rolls per value. Given a `plan` (the counts of an identical earlier
        # pass), the last pick of a value becomes a roll, so dead values leave the stack as early as possible.
        self.accesses: dict[int, int] = {}
        self.plan, self.active = plan, True

    def access(self, v: V) -> bool:
        """Record an access; True when a planned pick is the value's last access."""
        n = self.accesses.get(v.sid, 0) + 1
        self.accesses[v.sid] = n
        return self.active and self.plan is not None and self.plan.get(v.sid) == n

    def depth(self, v: V) -> int:
        st = self.st
        for i in range(len(st) - 1, -1, -1):
            if st[i] is v:
                return len(st) - 1 - i
        raise KeyError(v)

    def has(self, v: V) -> bool:
        return any(x is v for x in self.st)

    def top(self, k: int = 0) -> V:
        return self.st[-1 - k]

    def op(self, name: str, pops: int, *pushes: V) -> "Asm":
        self.s.op(name)
        assert len(self.st) >= pops, name
        if pops:
            del self.st[-pops:]
        self.st.extend(pushes)
        return self

    def raw(self, script: Script, pops: int, *pushes: V) -> "Asm":
        self.s.extend(script)
        if pops:
            del self.st[-pops:]
        self.st.extend(pushes)
        return self

    def push(self, value, v: V | None = None) -> V:
        v = v or V("k")
        if isinstance(value, int):
            self.s.int(value)
            if not v.bound:
                v.bound = value + 1
        else:
            self.s.data(value)
        self.st.append(v)
        return v

    def pick(self, v: V) -> V:
        if self.access(v):
            V.serial += 1  # the copy a pick would have made, so serials match the planning pass
            return self._roll(v)
        d = self.depth(v)
        c = V(v.tag, v.bound, v.ext)
        if d == 0:
            self.s.op("DUP")
        elif d == 1:
            self.s.op("OVER")
        else:
            self.s.int(d).op("PICK")
        self.st.append(c)
        return c

    def roll(self, v: V) -> V:
        self.access(v)
        return self._roll(v)

    def _roll(self, v: V) -> V:
        d = self.depth(v)
        if d == 0:
            return v
        if d == 1:
            self.s.op("SWAP")
        elif d == 2:
            self.s.op("ROT")
        else:
            self.s.int(d).op("ROLL")
        del self.st[len(self.st) - 1 - d]
        self.st.append(v)
        return v

    def fetch(self, v: V, consume: bool) -> V:
        return self.roll(v) if consume else self.pick(v)

    def drop(self, v: V) -> None:
        self.roll(v)
        self.op("DROP", 1)

    def call(self, fid: int, pops: int, *pushes: V) -> "Asm":
        self.s.callmacro(fid)  # the function id; `renumber_calls` turns it into the declaration index
        if pops:
            del self.st[-pops:]
        self.st.extend(pushes)
        return self
