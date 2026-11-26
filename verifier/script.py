"""Tapleaf 0xC2 assembler with a symbolic stack model.

`Script` is a byte buffer with minimal pushes. `Asm` emits into a `Script` while tracking a list of symbolic values
(`V`) that mirrors the real stack, so every PICK/ROLL depth is computed from the model instead of written by hand.
"""

OPS = {
    "IF": 0x63, "ENDIF": 0x68, "VERIFY": 0x69,
    "2DROP": 0x6D, "DROP": 0x75, "DUP": 0x76,
    "OVER": 0x78, "PICK": 0x79, "ROLL": 0x7A, "ROT": 0x7B, "SWAP": 0x7C, "CAT": 0x7E, "SUBSTR": 0x7F,
    "LEFT": 0x80, "RIGHT": 0x81, "SIZE": 0x82, "AND": 0x84, "OR": 0x85, "XOR": 0x86, "EQUAL": 0x87,
    "EQUALVERIFY": 0x88, "2DIV": 0x8E, "ADD": 0x93, "SUB": 0x94, "MUL": 0x95, "MOD": 0x97, "LSHIFT": 0x98,
    "RSHIFT": 0x99, "NUMEQUAL": 0x9C, "NUMEQUALVERIFY": 0x9D, "SHA256": 0xA8,
    # Reusable macros draft: declarations open the script; a reference is OP_CALLMACRO <CompactSize index>.
    "MACRO": 0xD0, "CALLMACRO": 0xD1,
}


def compact(n: int) -> bytes:
    """Canonical CompactSize."""
    if n < 253:
        return bytes([n])
    if n <= 0xFFFF:
        return b"\xfd" + n.to_bytes(2, "little")
    return b"\xfe" + n.to_bytes(4, "little")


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
        """Minimal push: empty and 1..16 use their dedicated opcodes. OP_1NEGATE is OP_SUCCESS in leaf 0xC2, where
        the single byte 0x81 is pushed directly."""
        n = len(value)
        if n == 0:
            self.code.append(0x00)
            return self
        if n == 1 and 1 <= value[0] <= 16:
            self.code.append(0x50 + value[0])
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


def sparse_int(n: int) -> Script:
    """Script that leaves n on the stack, built from n's nonzero byte runs (a run continues across fewer than six
    zero bytes) with LSHIFT and ADD when that is shorter than pushing n."""
    b = num(n)
    if len(b) < 8:
        return Script().int(n)
    runs: list[list[int]] = []
    for i, x in enumerate(b):
        if x and runs and i - runs[-1][1] < 6:
            runs[-1][1] = i + 1
        elif x:
            runs.append([i, i + 1])
    s = Script()
    top = len(runs) - 1
    s.int(int.from_bytes(b[runs[top][0]:runs[top][1]], "little"))
    for k in range(top - 1, -1, -1):
        s.int(8 * (runs[k + 1][0] - runs[k][0])).op("LSHIFT")
        s.int(int.from_bytes(b[runs[k][0]:runs[k][1]], "little")).op("ADD")
    if runs[0][0]:
        s.int(8 * runs[0][0]).op("LSHIFT")
    return s if len(s.code) < len(Script().int(n).code) else Script().int(n)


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

    __slots__ = ("tag", "bound", "ext", "sid", "root")
    serial = 0

    def __init__(self, tag: str = "", bound: int = 0, ext: bool = False) -> None:
        self.tag, self.bound, self.ext = tag, bound, ext
        self.sid = V.serial
        self.root: "V | None" = None  # the value this one is a copy of
        V.serial += 1

    def value(self) -> "V":
        return self.root or self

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
        # Program recording (verifier/program.py): every operation with the values it reads and makes.
        self.rec: list | None = None
        self.used: dict = {}
        self.bodies: set[int] = set()  # macros whose bodies are recorded on their own (the query body)

    def record(self, results: list, reads: int, code: bytes, fid: int | None = None) -> None:
        if self.rec is not None:
            self.rec.append((list(results), [v.value() for v in self.st[len(self.st) - reads:]] if reads
                             else [], bytes(code), fid))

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

    def top(self) -> V:
        return self.st[-1]

    def op(self, name: str, pops: int, *pushes: V) -> "Asm":
        self.s.op(name)
        assert len(self.st) >= pops, name
        self.record(pushes, pops, bytes([OPS[name]]))
        if pops:
            del self.st[-pops:]
        self.st.extend(pushes)
        return self

    def raw(self, script: Script, pops: int, *pushes: V, reads: int = 0) -> "Asm":
        """`reads`: how many items the instructions read, where they leave some of them in place."""
        reads = max(reads, pops)
        self.record(self.st[len(self.st) - reads:len(self.st) - pops] + list(pushes), reads, script.code)
        self.s.extend(script)
        if pops:
            del self.st[-pops:]
        self.st.extend(pushes)
        return self

    def push(self, value, v: V | None = None) -> V:
        v = v or V("k")
        n = len(self.s.code)
        if isinstance(value, int):
            self.s.int(value)
            if not v.bound:
                v.bound = value + 1
        else:
            self.s.data(value)
        self.record([v], 0, self.s.code[n:])
        self.st.append(v)
        return v

    def pick(self, v: V) -> V:
        if self.access(v):
            # The planned last read moves the value instead of copying it. From here on it stands for the copy the
            # planning pass made, so it takes that copy's serial and the copy's planned reads.
            sid = V.serial
            V.serial += 1
            self._roll(v).sid = sid
            return v
        d = self.depth(v)
        c = V(v.tag, v.bound, v.ext)
        c.root = v.value()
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

    def add_n(self, n: int, out: V) -> V:
        """Sum of the top n values."""
        self.record([out], n, bytes([OPS["ADD"]]) * (n - 1))
        self.s.add_n(n)
        del self.st[-n:]
        self.st.append(out)
        return out

    def drop_n(self, n: int) -> None:
        if self.rec is not None:
            self.rec += [("drop", v.value()) for v in self.st[len(self.st) - n:]]
        self.s.drop_n(n)
        del self.st[len(self.st) - n:]

    def relabel(self, v: V) -> V:
        """The top value under a new name and bound (the same item)."""
        v.root = self.st[-1].value()
        self.st[-1] = v
        return v

    def substr(self, begin: int, size: int, v: V | None = None) -> "Asm":
        """(s -- s[begin:begin+size]); LEFT when begin is 0."""
        if begin:
            self.push(begin)
        self.push(size)
        return self.op("SUBSTR" if begin else "LEFT", 3 if begin else 2, v or V())

    def call(self, fid: int, pops: int, *pushes: V) -> "Asm":
        body = self.used.get(fid)
        if self.rec is not None and fid in self.bodies:
            self.rec.append(("call", fid, [v.value() for v in self.st]))
        elif self.rec is not None:
            self.record(pushes, pops, body.code if isinstance(body, Script) else assemble(body).code, fid)
        self.s.callmacro(fid)
        if pops:
            del self.st[-pops:]
        self.st.extend(pushes)
        return self
