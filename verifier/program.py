"""The verifier as a source for gsr-tooling's `gsr build`, in which every operation names the values it reads and makes.

`Gen(..., record=True).generate()` records the operations; `source()` writes them out, the query body as a `sub`
that the main code calls once per query. `gsr build --program` expands the source into the program that
`gsr schedule --verify` checks the generated script against, and `gsr build` alone compiles the source itself.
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
    """Value names: the value's tag and a serial number, unique within one scope."""
    def __init__(self) -> None:
        self.names: dict[int, str] = {}
        self.keep: list[V] = []  # the named values, so that their ids stay theirs

    def __call__(self, v: V) -> str:
        v = v.value()
        if id(v) not in self.names:
            self.keep.append(v)
            tag = re.sub(r"[^A-Za-z0-9]", "", v.tag) or "v"
            self.names[id(v)] = f"{tag if tag[0].isalpha() else 'v' + tag}_{len(self.names)}"
        return self.names[id(v)]


def write(entry: tuple, name: Names) -> str:
    """One recorded operation as a line: `results = operands : instructions`, `raw` where the check cannot look in."""
    results, operands, code = entry[:3]
    ops, res, ins = [name(v) for v in operands], [name(v) for v in results], tokens(code)
    if code == bytes([OPS["DROP"]]) and not results:
        return f"drop {ops[0]}"
    raw = "raw " if OPAQUE & set(ins) else ""
    if raw:
        # A raw line consumes its operands: an item it leaves in place comes back as a new value.
        for i, v in enumerate(results):
            if res[i] in ops:
                res[i] = name.names[id(v.value())] = res[i] + "r"
    return f"{raw}{''.join(r + ' ' for r in res)}= {' '.join(ops + [':'] + ins)}"


def source(gen) -> str:
    """The verifier as a `gsr build` source: the query body as a `sub`, which the main code calls once per query."""
    rec, ok, init = gen.program
    body, body_init = gen.body_program
    name, local = Names(), Names()
    read = {id(v.value()) for e in body if e[0] != "drop" for v in e[1]}
    takes = [k for k, v in enumerate(body_init) if id(v.value()) in read]  # a sub reads every value it takes
    out = ["in " + " ".join(name(v) for v in init), f"out {name(ok)}", "",
           f"sub query({', '.join(local(body_init[k]) for k in takes)}):"]
    for e in body:
        out.append("    " + (f"drop {local(e[1])}" if e[0] == "drop" else write(e, local)))
    out.append("")
    for entry in rec:
        if entry[0] == "drop":
            out.append(f"drop {name(entry[1])}")
        elif entry[0] == "call":
            at = entry[2][len(entry[2]) - len(body_init):]
            out.append(f"query({', '.join(name(at[k]) for k in takes)})")
        else:
            out.append(write(entry, name))
    return "\n".join(out) + "\n"
