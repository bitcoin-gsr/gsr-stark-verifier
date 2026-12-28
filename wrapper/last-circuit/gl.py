"""Goldilocks, its cubic extension F_p[X]/(X^3 - X - 1) (as ZisK), and Poseidon2 of width 8.

The permutation is the Poseidon2 instance for Goldilocks with t = 8 of the reference implementation
(HorizenLabs/poseidon2, poseidon2_instance_goldilocks.rs: S-box x^7, 8 full and 22 partial rounds, the paper's
external matrix, the internal matrix "all ones plus a diagonal"). Its round constants are made here by the
Poseidon papers' Grain generator and are those of that file; the diagonal is copied from it (MAT_DIAG8_M_1) and is
also Plonky3's. The reference has no known-answer test for t = 8.
"""
from __future__ import annotations

P = 2 ** 64 - 2 ** 32 + 1
ZERO, ONE = (0, 0, 0), (1, 0, 0)


def root(log_n: int) -> int:
    """A root of unity of order 2^log_n (7 generates the multiplicative group, whose order 2^32 (2^32 - 1) has
    no larger power of 2)."""
    assert log_n <= 32
    return pow(7, (P - 1) >> log_n, P)


def inv(a: int) -> int: return pow(a, P - 2, P)
def lift(a: int) -> tuple: return (a % P, 0, 0)
def e_add(a, b): return ((a[0] + b[0]) % P, (a[1] + b[1]) % P, (a[2] + b[2]) % P)
def e_sub(a, b): return ((a[0] - b[0]) % P, (a[1] - b[1]) % P, (a[2] - b[2]) % P)
def e_scale(c: int, a): return (c * a[0] % P, c * a[1] % P, c * a[2] % P)
def e_x(a): return (a[2], (a[0] + a[2]) % P, a[1])          # times X: X^3 = X + 1


def e_inv(a):
    """By the adjugate of the matrix of multiplication by a."""
    m = [a, e_x(a), e_x(e_x(a))]                               # columns: a, a X, a X^2
    def minor(r0, r1, c0, c1): return (m[c0][r0] * m[c1][r1] - m[c1][r0] * m[c0][r1]) % P
    co = [minor(1, 2, 1, 2), -minor(1, 2, 0, 2), minor(1, 2, 0, 1)]      # cofactors of the first row
    k = inv((m[0][0] * co[0] + m[1][0] * co[1] + m[2][0] * co[2]) % P)
    return tuple(c * k % P for c in co)


def e_mul(a, b):
    a0, a1, a2 = a
    b0, b1, b2 = b
    d3, d4 = a1 * b2 + a2 * b1, a2 * b2
    return ((a0 * b0 + d3) % P, (a0 * b1 + a1 * b0 + d3 + d4) % P, (a0 * b2 + a1 * b1 + a2 * b0 + d4) % P)


# ------------------------------------------------------------------ the permutation
WIDTH, HALF_FULL, PARTIAL = 8, 4, 22
SBOXES = 2 * HALF_FULL * WIDTH + PARTIAL                     # 86 committed S-box outputs per permutation


def _grain(n: int, t: int, full: int, partial: int, count: int) -> list:
    """Round constants as the Poseidon reference scripts make them: a Grain LFSR seeded with the instance (prime
    field, S-box x^alpha, n bits, width, rounds), bits taken in pairs, elements by rejection."""
    bits = [int(b) for b in f"010000{n:012b}{t:012b}{full:010b}{partial:010b}" + "1" * 30]

    def step():
        bits.append(bits[62] ^ bits[51] ^ bits[38] ^ bits[23] ^ bits[13] ^ bits[0])
        del bits[0]
        return bits[-1]

    def bit():
        first = step()
        while not first:                           # a pair that starts with 0 is dropped
            step()
            first = step()
        return step()
    for _ in range(160):
        step()
    out = []
    while len(out) < count:
        v = int("".join(str(bit()) for _ in range(n)), 2)
        if v < P:
            out.append(v)
    return out


_RC = _grain(64, WIDTH, 2 * HALF_FULL, PARTIAL, 2 * HALF_FULL * WIDTH + PARTIAL)
_SPLIT = HALF_FULL * WIDTH
RC_FULL = [(_RC[:_SPLIT] + _RC[_SPLIT + PARTIAL:])[WIDTH * r:WIDTH * r + WIDTH] for r in range(2 * HALF_FULL)]
RC_PART = _RC[_SPLIT:_SPLIT + PARTIAL]
DIAG = [0xa98811a1fed4e3a5, 0x1cc48b54f377e2a0, 0xe40cd4f6c5609a26, 0x11de79ebca97a4a3,
        0x9177c73d8b7e929c, 0x2a6fe8085797e791, 0x3de6e93329f8d5ad, 0x3f7af9125da962fe]
assert RC_FULL[0][0] == 0xdd5743e7f2a5a5d9 and RC_PART[0] == 0x488897d85ff51f56 and RC_FULL[7][7] == 0x95f2394459fbc25e
assert (1 + sum(inv(d) for d in DIAG)) % P                    # the internal matrix is invertible


class Base:
    """Field operations on plain integers mod p."""
    @staticmethod
    def add(a, b): return (a + b) % P
    @staticmethod
    def sub(a, b): return (a - b) % P
    @staticmethod
    def mul(a, b): return a * b % P
    @staticmethod
    def addc(a, c): return (a + c) % P            # c: a base-field constant
    @staticmethod
    def mulc(c, a): return c * a % P
    small = mulc                                  # c: a constant of a few bits
    @staticmethod
    def pow7(a): return pow(a, 7, P)


def external(F, s):
    """circ(2 M4, M4) with M4 = [[5,7,1,3],[4,6,1,1],[1,3,5,7],[1,1,4,6]] (Poseidon2 paper)."""
    out = []
    for c in (0, 4):
        a, b, d, e = s[c:c + 4]
        out += [F.add(F.add(F.small(5, a), F.small(7, b)), F.add(d, F.small(3, e))),
                F.add(F.add(F.small(4, a), F.small(6, b)), F.add(d, e)),
                F.add(F.add(a, F.small(3, b)), F.add(F.small(5, d), F.small(7, e))),
                F.add(F.add(a, b), F.add(F.small(4, d), F.small(6, e)))]
    return [F.add(F.small(2, out[i]), out[(i + 4) % 8]) for i in range(8)]


def internal(F, s):
    total = s[0]
    for x in s[1:]:
        total = F.add(total, x)
    return [F.add(total, F.mulc(DIAG[i], s[i])) for i in range(WIDTH)]


def _rounds(F, inp, cell) -> list:
    """The permutation's outputs; cell(x) gives the output of the next S-box, whose input is x."""
    s = external(F, list(inp))
    for r in range(2 * HALF_FULL):
        if r == HALF_FULL:
            for j in range(PARTIAL):
                s = internal(F, [cell(F.addc(s[0], RC_PART[j]))] + s[1:])
        s = external(F, [cell(F.addc(s[i], RC_FULL[r][i])) for i in range(WIDTH)])
    return s


def perm_air(F, inp, sbox):
    """The permutation as constraints: sbox[k] is the k-th S-box output, in order. Returns (the 86 constraint
    values, zero iff the cells are right; the 8 outputs as expressions of the last eight cells)."""
    cons, cells = [], iter(sbox)

    def cell(x):
        c = next(cells)
        cons.append(F.sub(c, F.pow7(x)))
        return c
    return cons, _rounds(F, inp, cell)


PERM_WORDS = [c for r in RC_FULL for c in r] + RC_PART + DIAG


def _library():
    """perm_cells by ../prover's library, if it is built (cargo build --release --offline there): in Python the
    permutation is most of the time of the last circuit's trace."""
    import ctypes, sys
    from pathlib import Path
    lib = Path(__file__).resolve().parent.parent / "prover/target/release" / ("libprover.dylib" if sys.platform == "darwin" else "libprover.so")
    if not lib.exists():
        return None
    run, words, consts = ctypes.CDLL(str(lib)).perm_cells, ctypes.c_uint64 * 102, (ctypes.c_uint64 * 94)(*PERM_WORDS)

    def cells(inp):
        io = words(*[x % P for x in inp])
        run(consts, io)
        return io[8:94], io[94:]
    return cells


def perm_cells(inp, library=_library()) -> tuple:
    """(the 86 S-box outputs, the 8 outputs) of the permutation on 8 integers; library=None: by the code here."""
    if library:
        return library(inp)
    cells = []

    def cell(x):
        cells.append(pow(x, 7, P))
        return cells[-1]
    return cells, _rounds(Base, inp, cell)


# a library built from another version of the prover would otherwise go unnoticed; test.py compares on more inputs
assert all(perm_cells(inp) == perm_cells(inp, None) for inp in ([0] * 8, [P - 1] * 8, [3 ** i for i in range(8)])), "rebuild ../prover"


def perm(inp) -> list: return perm_cells(inp)[1]


def sponge(elems) -> list:
    """Digest (4 elements) of a list whose length is a multiple of 4: overwrite 4, permute, repeat."""
    assert len(elems) % 4 == 0
    s = [0] * 8
    for c in range(0, len(elems), 4):
        s = perm(list(elems[c:c + 4]) + s[4:])
    return s[:4]


def node(left, right) -> list: return perm(list(left) + list(right))[:4]


# ------------------------------------------------------------------ transforms
def ntt(a: list, log_n: int) -> list:
    """Values on <root(log_n)> of the polynomial with coefficients a (integers, length 2^log_n)."""
    n = 1 << log_n
    a = [a[int(format(i, f"0{log_n}b")[::-1], 2)] for i in range(n)] if log_n else list(a)
    length = 2
    while length <= n:
        half, w = length >> 1, pow(root(log_n), n // length, P)
        tw = [1] * half
        for i in range(1, half):
            tw[i] = tw[i - 1] * w % P
        for s in range(0, n, length):
            for i in range(half):
                u, v = a[s + i], a[s + i + half] * tw[i] % P
                a[s + i], a[s + i + half] = (u + v) % P, (u - v) % P
        length <<= 1
    return a


if __name__ == "__main__":
    import random, time
    rng = random.Random(1)
    a, b, c = [tuple(rng.randrange(P) for _ in range(3)) for _ in range(3)]
    assert e_mul(a, e_mul(b, c)) == e_mul(e_mul(a, b), c) and e_mul(a, e_add(b, c)) == e_add(e_mul(a, b), e_mul(a, c))
    X = (0, 1, 0)
    assert e_mul(X, e_mul(X, X)) == (1, 1, 0) and e_x(a) == e_mul(a, X)
    inp = [rng.randrange(P) for _ in range(8)]
    cells, out = perm_cells(inp)
    cons, out2 = perm_air(Base, inp, cells)
    assert len(cells) == SBOXES and not any(cons) and out2 == out
    bad = list(cells); bad[40] ^= 1
    assert any(perm_air(Base, inp, bad)[0])
    poly = [rng.randrange(P) for _ in range(16)]
    w = root(4)
    assert ntt(poly, 4) == [sum(cf * pow(w, i * e, P) for e, cf in enumerate(poly)) % P for i in range(16)]
    assert pow(root(5), 16, P) == P - 1
    t = time.time()
    for _ in range(2000):
        perm(inp)
    print(f"field, permutation and transform checks pass; {(time.time() - t) / 2000 * 1e6:.0f} us per permutation")
