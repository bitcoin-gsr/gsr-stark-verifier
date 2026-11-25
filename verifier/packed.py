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
MUL_IN_BOUND = 1 << 36  # ext_mul inputs: products of 4 terms stay below 2**74 per lane
REDUCED = 4 * P  # Barrett output bound


def pack(values: list[int]) -> int:
    return sum(v << (W * i) for i, v in enumerate(values))


def lane_mask(bits: int, lanes: int = LANES) -> int:
    return pack([(1 << bits) - 1] * lanes)


BARRETT_BITS = 78  # Barrett input bound: lanes < 2**78


def barrett_ops() -> list:
    """Lane-wise x -> x - q*P with q = floor-estimate(x / P); needs lanes < 2**78, returns lanes < 4P."""
    a, b = 30, BARRETT_BITS - 30
    m = (1 << BARRETT_BITS) // P
    assert b + m.bit_length() <= W
    return ["DUP", a, "RSHIFT", lane_mask(W - a), "AND", m, "MUL", b, "RSHIFT", lane_mask(W - b), "AND",
            P, "MUL", "SUB"]


EXT_PRODUCT = 1 << 74
EXT_K = P * -(-(NBETA_ABS * EXT_PRODUCT) // P)
EXT_K4 = pack([EXT_K] * LANES)
EXT_MASK4 = (1 << (W * LANES)) - 1
assert EXT_K + EXT_PRODUCT <= 1 << BARRETT_BITS


def ext_mul_ops() -> list:
    """(a b -- a*b) for lanes < 2**36; result lanes < 4P."""
    return ["MUL", "DUP", EXT_MASK4, "AND", EXT_K4, "ADD", "SWAP", W * LANES, "RSHIFT", NBETA_ABS, "MUL",
            "SUB"] + barrett_ops()


CANON_C2 = pack([(1 << 33) - 2 * P] * LANES)
CANON_C1 = pack([(1 << 32) - P] * LANES)
LANE_ONES = pack([1] * LANES)


def canon_ops() -> list:
    """(x -- canonical x) for lanes < 4P: subtract 2P where lane >= 2P, then P where lane >= P."""
    return ["DUP", CANON_C2, "ADD", 33, "RSHIFT", LANE_ONES, "AND", 2 * P, "MUL", "SUB",
            "DUP", CANON_C1, "ADD", 32, "RSHIFT", LANE_ONES, "AND", P, "MUL", "SUB"]


ZERO8 = bytes(8)


def column_ops(stride: int) -> list:
    """(s off -- packed) for the little-endian words w0..w3 of s at byte offsets off + 4 * stride * j:
    w0 | 0^8 | w1 | 0^8 | w2 | 0^8 | w3. Stride 1 spreads four consecutive words."""
    b = 4 * stride
    return [3 * b + 4, "SUBSTR", "DUP", 4, "LEFT", ZERO8, "CAT", "OVER", b, 4, "SUBSTR", "CAT", ZERO8, "CAT",
            "OVER", 2 * b, 4, "SUBSTR", "CAT", ZERO8, "CAT", "SWAP", 4, "RIGHT", "CAT"]


def spread_ops() -> list:
    return column_ops(1)
