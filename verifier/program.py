"""The verifier as a program of named operations, in the notation of gsr-tooling's `gsr schedule` and `gsr build`.

`Gen(..., record=True).generate()` records every operation with the values it reads and makes; `program()` writes
them out, the query body once per query, so that `gsr schedule --verify` can check the generated script against it.
"""
import re

from script import OPS, V

NAMES = {v: k for k, v in OPS.items()}
OPAQUE = {"IF", "PICK", "ROLL"}  # instructions the check takes only as `raw` lines


def tokens(code: bytes) -> list[str]:
    """Instructions as text: opcode names, small numbers in decimal, other pushes as 0x…."""
    out, i = [], 0
    while i < len(code):
        b = code[i]
        i += 1
        if b == 0:
            out.append("0")
        elif 0x51 <= b <= 0x60:
            out.append(str(b - 0x50))
        elif b <= 0x4E:
            n = b if b <= 75 else int.from_bytes(code[i:i + (1, 2, 4)[b - 0x4C]], "little")
            i += 0 if b <= 75 else (1, 2, 4)[b - 0x4C]
            out.append("0x" + code[i:i + n].hex())
            i += n
        else:
            out.append(NAMES[b])
    return out


class Names:
    def __init__(self) -> None:
        self.names: dict[int, str] = {}
        self.keep: list[V] = []

    def __call__(self, v: V, suffix: str = "") -> str:
        v = v.value()
        if id(v) not in self.names:
            self.keep.append(v)
            tag = re.sub(r"[^A-Za-z0-9]", "", v.tag) or "v"
            self.names[id(v)] = f"{tag if tag[0].isalpha() else 'v' + tag}_{len(self.names)}{suffix}"
        return self.names[id(v)]

    def rename(self, v: V, new: str) -> str:
        self.names[id(v.value())] = new
        return new


def write(entry: tuple, name: "Names", suffix: str) -> str:
    results, operands, code = entry[:3]
    ops = [name(v, suffix) for v in operands]
    res = [name(v, suffix) for v in results]
    if OPAQUE & set(tokens(code)):
        # A raw line consumes its operands: an item it leaves in place comes back as a new value.
        for i, v in enumerate(results):
            if res[i] in ops:
                res[i] = name.rename(v, res[i] + "r")
    return line(res, ops, code)


def line(results: list[str], operands: list[str], code: bytes) -> str:
    ins = tokens(code)
    raw = "raw " if OPAQUE & set(ins) else ""
    ins = " ".join(ins)
    if code == bytes([OPS["DROP"]]) and not results:
        return f"drop {operands[0]}"
    return f"{raw}{' '.join(results)} = {' '.join(operands)} : {ins}".lstrip() if results else \
        f"{raw}= {' '.join(operands)} : {ins}"


def program(gen) -> str:
    rec, ok, init = gen.program
    body, body_init = gen.body_program
    name = Names()
    out = ["in " + " ".join(name(v) for v in init), f"out {name(ok)}"]
    q = 0
    for entry in rec:
        if entry[0] == "drop":
            out.append(f"drop {name(entry[1])}")
        elif entry[0] == "call":
            out.append(f"# query {q}")
            stack = entry[2]
            # The body starts on the top len(body_init) items of the stack at the call.
            local = Names()
            for v, w in zip(body_init, stack[len(stack) - len(body_init):]):
                local.names[id(v.value())] = name(w)
                local.keep.append(v)
            for e in body:
                if e[0] == "drop":
                    out.append(f"drop {local(e[1], f'q{q}')}")
                else:
                    out.append(write(e, local, f"q{q}"))
            q += 1
        else:
            out.append(write(entry, name, ""))
    return "\n".join(out) + "\n"
