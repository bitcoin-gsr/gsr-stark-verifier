"""A program's text for RegScript's assembler: regions, cursors and routines by name, and the field's arithmetic.

Goldilocks words are eight big-endian bytes, always below p. An element of the cubic extension is 24 bytes, its
coefficients c2, c1, c0: the wire's 24 bytes (c0, c1, c2, each little-endian) reversed. The first region, m0,
is a stack of elements, and the arithmetic's routines work on its top. r12, r13 and r14 hold p, p - 1 and
2^32 - 1 throughout; r11 is the transcript's state.
"""
from __future__ import annotations

import re

P = 2 ** 64 - 2 ** 32 + 1


def word(x: int) -> str: return "0x" + (x % (1 << 64)).to_bytes(8, "big").hex()
def ext(e) -> str: return "0x" + b"".join(c.to_bytes(8, "big") for c in reversed(e)).hex()


# ---- words: MULADD lo hi a b c d writes a * b + c + d as (lo, hi)
def fold(lo, hi, times=1): return f"MULADD {lo} {hi} {hi} r14 {lo} b0; " * times        # hi 2^64 + lo = hi (2^32 - 1) + lo
def canon(x, t): return f"LT {t} r13 {x}; " + fold(x, t)                               # below p, from below 2^64
def mulc(d, t, a, b): return f"MUL {d} {t} {a} {b}; " + fold(d, t, 3) + canon(d, t)
def mac(acc, t, a, b): return f"MULADD {acc} {t} {a} {b} {acc} b0; " + fold(acc, t, 3)   # acc <- acc + a b, below 2^64 again
def subc(d, t, a, b): return f"LT {t} {a} {b}; SUB {d} {a} {b}; MULADD {d} {t} {t} r12 {d} b0; "      # t apart from a, b, d
def addc(d, t, u, a, b): return f"SUB {u} r12 {b}; " + subc(d, t, a, u)                # u apart from a, t


def split(src, c0, c1, c2): return f"SLICE bytes {c2} {src} 0 8; SLICE bytes {c1} {src} 8 8; SLICE bytes {c0} {src} 16 8; "


class Program:
    def __init__(self):
        self.regions, self.cursors, self.routines, self.main = {}, {}, {}, []

    def region(self, name: str, decl: str, slots: int, cursors=()) -> None:
        """decl: "EMPTY u64", "FILL(0) u192", "EMPTY bytes520*" and so on."""
        assert name not in self.regions and slots > 0
        self.regions[name] = (len(self.regions), decl, slots, tuple(cursors))
        for c in cursors:
            self.cursors[c] = len(self.cursors)

    def routine(self, name: str, body: str, arity: int = 0) -> None:
        assert name not in self.routines
        self.routines[name] = (len(self.routines), arity, body)

    def resolve(self, text: str) -> str:
        """Names to numbers: @name a region (any other @name is a label), $name a cursor, &name a routine."""
        text = re.sub(r"@(\w+)", lambda m: f"m{self.regions[m[1]][0]}" if m[1] in self.regions else m[0], text)
        text = re.sub(r"\$(\w+)", lambda m: f"c{self.cursors[m[1]]}", text)
        return re.sub(r"&(\w+)", lambda m: f"f{self.routines[m[1]][0]}", text)

    def call(self, name: str) -> str: return f"CALL &{name} EXEC CLOBBER; "

    def source(self) -> str:
        out = []
        for name, (k, decl, slots, cursors) in self.regions.items():
            cur = f" CURSORS({', '.join(f'c{self.cursors[c]}' for c in cursors)})" if cursors else ""
            out.append(f"{decl} m{k}[{slots}]{cur};  # {name}")
        for name, (k, arity, body) in self.routines.items():
            args = ", ".join(f"r{i}" for i in range(arity))
            out.append(f"ROUTINE f{k}({args}) RETURNS () {{  # {name}\n{self.resolve(body)}\n}}")
        out.append("MAIN {\n" + self.resolve("\n".join(self.main)) + "\n}")
        return "\n".join(out) + "\n"


def field(pg: Program) -> None:
    """The extension's routines. mul, add, sub and xmul replace the stack's top. red3 folds (r1, r8) to one word in
    r1; red makes it canonical; redp pushes it. m0 takes words as well as elements."""
    pg.routine("red3", fold("r1", "r8", 3))
    pg.routine("red", "CALL &red3 EXEC CLOBBER; " + canon("r1", "r8"))
    pg.routine("redp", "CALL &red EXEC CLOBBER; PUSH m0 r1;")
    R3, RP = "CALL &red3 EXEC CLOBBER; ", "CALL &redp EXEC CLOBBER; "
    a, b = "POP r1 m0; POP r0 m0; " + split("r0", "r2", "r3", "r4"), split("r1", "r5", "r6", "r7")
    pg.routine("mul", a + b + (
        # d3 = a1 b2 + a2 b1 -> r8, d4 = a2 b2 -> r0, both below 2^64
        "MUL r8 r9 r3 r7; " + fold("r8", "r9") + "MULADD r8 r10 r4 r6 r8 b0; ADD r9 r9 r10; " + fold("r8", "r9", 3)
        + "MUL r0 r9 r4 r7; " + fold("r0", "r9", 3)
        # c0 = a0 b0 + d3 -> r1
        + "MULADD r1 r9 r2 r5 r8 b0; " + fold("r1", "r9", 3) + canon("r1", "r9")
        # c1 = a0 b1 + a1 b0 + d3 + d4 -> r10
        + "MULADD r10 r9 r2 r6 r8 r0; " + fold("r10", "r9") + "MULADD r10 r8 r3 r5 r10 b0; ADD r9 r9 r8; "
        + fold("r10", "r9", 3) + canon("r10", "r9")
        # c2 = a0 b2 + a1 b1 + a2 b0 + d4 -> r8
        + "MULADD r8 r9 r2 r7 r0 b0; " + fold("r8", "r9") + "MULADD r8 r0 r3 r6 r8 b0; ADD r9 r9 r0; " + fold("r8", "r9")
        + "MULADD r8 r0 r4 r5 r8 b0; ADD r9 r9 r0; " + fold("r8", "r9", 3) + canon("r8", "r9")
        + "JOIN push(m0) r8 r10 r1;"))
    pg.routine("sub", a + b + subc("r2", "r8", "r2", "r5") + subc("r3", "r8", "r3", "r6") + subc("r4", "r8", "r4", "r7")
               + "JOIN push(m0) r4 r3 r2;")
    pg.routine("add", a + b + addc("r2", "r8", "r5", "r2", "r5") + addc("r3", "r8", "r6", "r3", "r6")
               + addc("r4", "r8", "r7", "r4", "r7") + "JOIN push(m0) r4 r3 r2;")
    # times X: (a2, a0 + a2, a1)
    pg.routine("xmul", "POP r0 m0; " + split("r0", "r2", "r3", "r4") + addc("r5", "r8", "r6", "r2", "r4")
               + "JOIN push(m0) r3 r5 r4;")
    # every word of r0 is below p; it uses r2
    pg.routine("rcheck", "REPEAT(0..=2) { SLICE bytes[i] r2 r0 0 8; LT r2 r13 r2; VERIFY_EQUAL r2 z8; }")
    # a challenge from the 32 bytes in r0, onto the stack: each coefficient is ten bytes, little-endian, mod p
    pg.routine("chal", "BYTEREV r0 r0; REPEAT(0..=2) { SLICE bytes[i] r2 r0 2 10; SLICE bytes r1 r2 2 8; SLICE bytes r8 r2 0 2 PAD 8; "
               + RP + "} JOIN push(m0) pop(m0):3;")


START = "INVERT r14 z4; JOIN r14 z4 r14; SUB r12 b0 r14; SUB r13 r12 b1;"
