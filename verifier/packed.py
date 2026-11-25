"""Packed BabyBear arithmetic for BIP 441 Script (Tapleaf 0xC2).

An extension element (x^4 = -11) is one unsigned integer holding coefficient k in the 96-bit lane at bit 96*k.
Lanes are lazily reduced: every value carries a compile-time exclusive bound per lane, and each Script fragment
here states the input bound it needs and the output bound it guarantees. A base-field value is a scalar, which is
an extension element whose upper lanes are zero.
"""
from babybear import P

W = 96
LANES = 4
NBETA_ABS = 11
REDUCED = 2 * P  # Barrett output bound


def pack(values: list[int]) -> int:
    return sum(v << (W * i) for i, v in enumerate(values))


def lane_mask(bits: int, lanes: int = LANES) -> int:
    return pack([(1 << bits) - 1] * lanes)


BARRETT_BITS = 78  # Barrett input bound: lanes < 2**78


def barrett_ops() -> list:
    """Lane-wise x -> x - q*P with q = floor-estimate(x / P); needs lanes < 2**78, returns lanes < 2P."""
    a, b = 30, BARRETT_BITS - 30
    m = (1 << BARRETT_BITS) // P
    assert b + m.bit_length() <= W
    return ["DUP", a, "RSHIFT", lane_mask(W - a), "AND", m, "MUL", b, "RSHIFT", lane_mask(W - b), "AND",
            P, "MUL", "SUB"]


# ext_mul inputs: the product of the two lane bounds is below EXT_PRODUCT. The product's lane i < 4 is a sum of i + 1
# terms, and lane i + 4, which is subtracted 11 times from lane i, a sum of 3 - i, so multiple i of P covers it.
EXT_PRODUCT = (1 << BARRETT_BITS) // 34 - P
EXT_K = [P * -(-NBETA_ABS * (3 - i) * EXT_PRODUCT // P) for i in range(LANES)]
assert all(k + (i + 1) * EXT_PRODUCT <= 1 << BARRETT_BITS for i, k in enumerate(EXT_K))
EXT_K4 = pack(EXT_K)
EXT_MASK4 = (1 << (W * LANES)) - 1


def ext_mul_ops() -> list:
    """(a b -- a*b) for lane bounds with a product below EXT_PRODUCT; result lanes < 2P."""
    return ["MUL", "DUP", EXT_MASK4, "AND", EXT_K4, "ADD", "SWAP", W * LANES, "RSHIFT", NBETA_ABS, "MUL",
            "SUB"] + barrett_ops()


CANON_C1 = pack([(1 << 32) - P] * LANES)
LANE_ONES = pack([1] * LANES)


def canon_ops() -> list:
    """(x -- canonical x) for lanes < 2P: subtract P where lane >= P."""
    return ["DUP", CANON_C1, "ADD", 32, "RSHIFT", LANE_ONES, "AND", P, "MUL", "SUB"]


ZERO8 = bytes(8)


def column_ops(stride: int) -> list:
    """(s off -- packed) for the little-endian words w0..w3 of s at byte offsets off + 4 * stride * j:
    w0 | 0^8 | w1 | 0^8 | w2 | 0^8 | w3. Stride 1 spreads four consecutive words."""
    b = 4 * stride
    return [3 * b + 4, "SUBSTR", "DUP", 4, "LEFT", ZERO8, "CAT", "OVER", b, 4, "SUBSTR", "CAT", ZERO8, "CAT",
            "OVER", 2 * b, 4, "SUBSTR", "CAT", ZERO8, "CAT", "SWAP", 4, "RIGHT", "CAT"]


def spread_ops() -> list:
    return column_ops(1)
