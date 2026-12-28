"""Goldilocks (p = 2^64 - 2^32 + 1) and its cubic extension F_p[X]/(X^3 - X - 1), on the host.

An extension element is a tuple of three integers, coefficient of X^0 first.
"""
P = (1 << 64) - (1 << 32) + 1
SHIFT = 7  # every evaluation domain of f_0 is the coset 7 * <w>


def w(bits: int) -> int:
    """ZisK's generator of the subgroup of order 2^bits."""
    return pow(7277203076849721926, 1 << (32 - bits), P)


ZERO, ONE = (0, 0, 0), (1, 0, 0)


def e(x: int) -> tuple:
    return (x % P, 0, 0)


def add(a: tuple, b: tuple) -> tuple:
    return tuple((x + y) % P for x, y in zip(a, b))


def sub(a: tuple, b: tuple) -> tuple:
    return tuple((x - y) % P for x, y in zip(a, b))


def scale(a: tuple, k: int) -> tuple:
    return tuple(x * k % P for x in a)


def mul(a: tuple, b: tuple) -> tuple:
    c = [0] * 5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    # X^3 = X + 1 and X^4 = X^2 + X
    return (c[0] + c[3]) % P, (c[1] + c[3] + c[4]) % P, (c[2] + c[4]) % P


def power(a: tuple, n: int) -> tuple:
    r = ONE
    while n:
        if n & 1:
            r = mul(r, a)
        a, n = mul(a, a), n >> 1
    return r


def inv(a: tuple) -> tuple:
    return power(a, P**3 - 2)


def horner(coeffs: list, x: tuple) -> tuple:
    r = ZERO
    for c in reversed(coeffs):
        r = add(mul(r, x), c)
    return r
