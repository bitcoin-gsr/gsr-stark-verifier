"""An accumulator machine whose run is the big step's transcript.

The big step's verifier, apart from its Merkle queries, is one fixed program for this machine. A row is one
Poseidon2 permutation of the transcript's sponge: it absorbs an extension element M and the row's own instruction
word W (overwriting the four rate elements), and updates an accumulator:

    KEEP     acc' = acc                    INPUT    acc' = M, data from outside
    SQUEEZE  acc' = the first three elements of the row's permutation output
    LOAD M   ADD acc + M   SUB acc - M   RSUB M - acc   MUL acc * M   FMA acc * B + M

In the second line M is the result of an earlier row (the cell the instruction names); elsewhere but INPUT it is
zero. A row may also copy its result to the register B. A row of the kind IMM has a constant as its whole
instruction word, and that is its result.

So every value the program reads was absorbed by the row that reads it, and every challenge depends on all rows
before it. The last circuit repeats the run row by row: it checks each read against the cell with a lookup whose
challenges are the last two rows' results, and the instruction words against the program's digest. For that
lookup every part of an instruction word must follow from the word alone, so the parts have fixed ranges:

    W = op + 16 setb + 32 mult + 512 cell      op < 16, mult < 16, cell < 6^6

mult is the number of rows that read this row's result (finish() adds KEEP rows that repeat a result read more
often).

What the verifier must compare with values of its own (the public values, what the queries compute, results that
must be zero) the program folds into one cell, `tie`: the sum of kappa^k times the k-th exported cell, kappa a
challenge drawn after all of them. One comparison binds each value only if those values are fixed before kappa
too: the row before kappa absorbs `bind`, which the last circuit pins to a digest of them.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass

from gl import P, ZERO, lift, e_add, e_sub, e_mul, perm

KEEP, INPUT, SQUEEZE, LOAD, ADD, SUB, RSUB, MUL, FMA = 0, 1, 2, 8, 9, 10, 11, 12, 13
IMM = -1                                 # its own kind of row, not an op code
READS = (LOAD, ADD, SUB, RSUB, MUL, FMA)  # the op codes with bit 3 set
MAXMULT, CELLS = 15, 6 ** 6


@dataclass
class Row:
    op: int
    src: int = None        # the row whose result it reads
    setb: bool = False
    imm: int = 0
    feed: tuple = None     # of an INPUT: ("public", i) or ("given", name); otherwise the proof's next element
    mult: int = 0

    @property
    def word(self) -> int:
        if self.op == IMM:
            return self.imm
        return self.op + 16 * self.setb + 32 * self.mult + 512 * (self.src or 0)


@dataclass
class Program:
    rows: list
    names: dict            # name -> row
    exports: list          # the names of the cells folded into the cell `tie`, in order

    def words(self) -> list: return [r.word for r in self.rows]

    def digest(self) -> tuple:
        """Of the instruction words, four a permutation: the last circuit's text rows."""
        s, words = [0] * 8, self.words()
        for c in range(0, len(words), 4):
            s = perm(words[c:c + 4] + s[4:])
        return tuple(s[:4])


class Builder:
    """Rows are emitted in order; a row's number is its result's name until finish() lays the program out."""

    def __init__(self):
        self.rows, self.names, self.consts = [], {}, {}
        self.cur = None                    # the row whose result the accumulator holds

    def _emit(self, op, src=None, setb=False, feed=None, name=None, imm=0) -> int:
        self.rows.append(Row(op, src, setb, imm, feed))
        self.cur = len(self.rows) - 1
        if name is not None:
            assert name not in self.names, name
            self.names[name] = self.cur
        return self.cur

    def keep(self, **kw): return self._emit(KEEP, **kw)
    def inp(self, **kw): return self._emit(INPUT, **kw)
    def squeeze(self, **kw): return self._emit(SQUEEZE, **kw)
    def load(self, x, **kw): return self._emit(LOAD, x, **kw)
    def add(self, x, **kw): return self._emit(ADD, x, **kw)
    def sub(self, x, **kw): return self._emit(SUB, x, **kw)
    def rsub(self, x, **kw): return self._emit(RSUB, x, **kw)
    def mul(self, x, **kw): return self._emit(MUL, x, **kw)
    def fma(self, x, **kw): return self._emit(FMA, x, **kw)

    def imm(self, c: int) -> int:
        """A cell holding the constant: the IMM row, then a row that repeats it for others to read."""
        c %= P
        if c not in self.consts:
            self._emit(IMM, imm=c)
            self.consts[c] = self.keep()
        return self.consts[c]

    # x op y for cells, loading only what the accumulator does not hold
    def sum(self, x, y):
        if self.cur == y:
            x, y = y, x
        if self.cur != x:
            self.load(x)
        return self.add(y)

    def prod(self, x, y):
        if self.cur == y:
            x, y = y, x
        if self.cur != x:
            self.load(x)
        return self.mul(y)

    def diff(self, x, y):
        if self.cur == y and x != y:
            return self.rsub(x)
        if self.cur != x:
            self.load(x)
        return self.sub(y)

    def finish(self, exports: list) -> Program:
        """Lays the rows out: a result read more than MAXMULT times is repeated by KEEP rows right after it
        (a constant by its two rows again), and KEEP rows before the last two rows (the lookup's challenges)
        make the count a multiple of four."""
        reads = [0] * len(self.rows)
        for r in self.rows:
            if r.src is not None:
                reads[r.src] += 1
        out, copies = [], []
        for k, r in enumerate(self.rows):
            out.append(Row(r.op, r.src, r.setb, r.imm, r.feed))
            copies.append([len(out) - 1])
            for _ in range(-(-reads[k] // MAXMULT) - 1):
                assert r.op != IMM
                if k and self.rows[k - 1].op == IMM:           # a constant again, so that constants stay in pairs
                    out.append(Row(IMM, imm=self.rows[k - 1].imm))
                out.append(Row(KEEP))
                copies[k].append(len(out) - 1)
        last = out[-2:]
        assert [r.op for r in last] == [SQUEEZE, SQUEEZE] and reads[-1] == reads[-2] == 0
        out[-2:] = [Row(KEEP) for _ in range(-len(out) % 4)] + last
        copies[-2:] = [[len(out) - 2], [len(out) - 1]]
        used = [0] * len(self.rows)
        for r in out:
            if r.src is not None:
                k, r.src = r.src, copies[r.src][used[r.src] // MAXMULT]
                used[k] += 1
                out[r.src].mult += 1
        assert all(r.mult <= MAXMULT and (r.op != IMM or r.mult == 0) for r in out) and len(out) <= CELLS
        assert all(r.src is None or r.src < i for i, r in enumerate(out))
        return Program(out, {n: copies[k][0] for n, k in self.names.items()}, list(exports))


class Blocked(Exception):
    pass


class Machine:
    """Runs a program. The proof's elements are put() in order; publics are the statement's; what the verifier
    computes on the way is given by name."""

    def __init__(self, prog: Program, publics: list = ()):
        self.prog, self.publics = prog, list(publics)
        self.pc, self.acc, self.b, self.s = 0, ZERO, ZERO, [0] * 8
        self.val, self.m = [], []                        # per row: its result, what it absorbed
        self.before = []                                 # per row: (acc, b) before it
        self.queue, self.given = deque(), {}

    def put(self, *vals):
        self.queue.extend(vals)

    def step(self):
        r = self.prog.rows[self.pc]
        m = ZERO
        if r.op == INPUT:
            if r.feed and r.feed[0] == "public":
                m = lift(self.publics[r.feed[1]])
            elif r.feed:
                if r.feed[1] not in self.given:
                    raise Blocked(r.feed[1])
                m = self.given[r.feed[1]]
            elif not self.queue:
                raise Blocked("input")
            else:
                m = self.queue.popleft()
        elif r.op in READS:
            m = self.val[r.src]
        self.before.append((self.acc, self.b))
        self.s = perm(list(m) + [r.word] + self.s[4:])
        acc = self.acc
        v = {IMM: lambda: lift(r.imm), KEEP: lambda: acc, INPUT: lambda: m, SQUEEZE: lambda: tuple(self.s[:3]),
             LOAD: lambda: m, ADD: lambda: e_add(acc, m), SUB: lambda: e_sub(acc, m), RSUB: lambda: e_sub(m, acc),
             MUL: lambda: e_mul(acc, m), FMA: lambda: e_add(e_mul(acc, self.b), m)}[r.op]()
        self.acc = v
        if r.setb:
            self.b = v
        self.val.append(v)
        self.m.append(m)
        self.pc += 1

    def run(self, upto: int = None) -> bool:
        """Runs up to and including a row, or as far as it can. False if it stopped for want of data."""
        end = len(self.prog.rows) if upto is None else upto + 1
        try:
            while self.pc < end:
                self.step()
        except Blocked:
            return False
        return True

    def get(self, name: str) -> tuple:
        row = self.prog.names[name]
        if not self.run(row):
            raise Blocked(name)
        return self.val[row]

    def index(self, seed: str, q: int, bits: int) -> int:
        """Query q's index from a challenge."""
        return perm(list(self.get(seed)) + [q + 1, 0, 0, 0, 0])[0] & ((1 << bits) - 1)

    def done(self) -> bool:
        return self.pc == len(self.prog.rows) and not self.queue

