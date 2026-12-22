"""Packed Goldilocks arithmetic for BIP 441 Script (Tapleaf 0xC2).

An element of the cubic extension (X^3 = X + 1) is one unsigned integer with coefficient k in the 160-bit lane at bit
160 * k. Lanes are lazily reduced: every value carries a compile-time exclusive bound per lane, and each fragment here
states the bound it needs and the bound it guarantees. A base-field value is a scalar, which is an extension element
whose upper lanes are zero.
"""
from goldilocks import P

W, LANES = 160, 3
LANE, ELEMENT = W // 8, LANES * W // 8  # bytes
BARRETT_BITS = 143  # reduction's input bound: lanes < 2^143
REDUCED = 3 * P  # its output bound
# The product's five lanes fold onto three: lane 1 takes the five products of lanes 1, 3 and 4, the most of any.
EXT_PRODUCT = (1 << BARRETT_BITS) // 5


def pack(values) -> int:
    return sum(v << (W * i) for i, v in enumerate(values))


# Quotients of the reduction, below 2^80, sit in the low ten bytes of their lanes.
LANE_MASK = b"\xff" * 10 + bytes(10)
Q_BITS = BARRETT_BITS - 64
MU = (1 << BARRETT_BITS) // P
assert (((1 << Q_BITS) - 1) * MU).bit_length() <= W


def masked_barrett_ops() -> list:
    """(x, x >> 64, LANE_MASK in every lane -- x - q * P): in every lane q <= x / P is the estimate
    ((x >> 64) * MU) >> Q_BITS, which falls short of x / P by less than 3."""
    return ["SWAP", "OVER", "AND", MU, "MUL", Q_BITS, "RSHIFT", "AND", P, "MUL", "SUB"]


def barrett_ops() -> list:
    """(x -- x mod P, plus 0, P or 2P) in every lane for lanes < 2^BARRETT_BITS."""
    return ["DUP", 64, "RSHIFT", LANE_MASK, "DUP", "DUP", "CAT", "CAT", *masked_barrett_ops()]


def ext_mul_ops() -> list:
    """(a b -- a * b) for lane bounds with a product of at most EXT_PRODUCT; result lanes < REDUCED."""
    return ["MUL", "DUP", ELEMENT, "LEFT", "SWAP", ELEMENT, 2 * ELEMENT, "SUBSTR", "DUP", W, "LSHIFT", "ADD", "ADD",
            *barrett_ops()]


def canon_ops() -> list:
    """(x -- x mod P) in every lane for lanes < REDUCED: twice subtract P times bit 64 and up of x + 2^64 - P."""
    once = ["DUP", pack([(1 << 64) - P] * LANES), "ADD", 64, "RSHIFT", pack([3] * LANES), "AND", P, "MUL", "SUB"]
    return once + once


def spread_ops() -> list:
    """(three 8-byte words -- packed)."""
    return ["DUP", 8, "LEFT", "OVER", 8, 8, "SUBSTR", W, "LSHIFT", "ADD", "SWAP", 16, 8, "SUBSTR", 2 * W, "LSHIFT",
            "ADD"]


def words_ops() -> list:
    """(canonical packed -- three 8-byte words)."""
    return [1 << (LANES * W), "ADD", "DUP", 8, "LEFT", "OVER", LANE, 8, "SUBSTR", "CAT", "SWAP", 2 * LANE, 8, "SUBSTR",
            "CAT"]
