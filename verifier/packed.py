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
MUL_IN_BOUND = 1 << 35  # ext_mul inputs: products of 4 terms stay below 2**72 per lane
REDUCED = 4 * P  # Barrett output bound


def pack(values: list[int]) -> int:
    return sum(v << (W * i) for i, v in enumerate(values))


def lane_mask(bits: int, lanes: int = LANES) -> int:
    return pack([(1 << bits) - 1] * lanes)


def barrett_bits(bound: int) -> int:
    assert (bound - 1).bit_length() <= 78, bound
    return 78


class Barrett:
    """Lane-wise x -> x - q*P with q = floor-estimate(x / P); needs lanes < 2**bits, returns lanes < 4P."""

    A = 30

    def __init__(self, bits: int) -> None:
        assert 36 <= bits <= 78
        self.bits = bits
        self.m = (1 << bits) // P
        self.b = bits - self.A
        assert (bits - self.A) + self.m.bit_length() <= W
        self.mask1 = lane_mask(W - self.A)
        self.mask2 = lane_mask(W - self.b)

    def ops(self) -> list:
        return ["DUP", self.A, "RSHIFT", self.mask1, "AND", self.m, "MUL", self.b, "RSHIFT", self.mask2, "AND",
                P, "MUL", "SUB"]


EXT_PRODUCT = 1 << 72
EXT_K = P * -(-(NBETA_ABS * EXT_PRODUCT) // P)
EXT_K4 = pack([EXT_K] * LANES)
EXT_MASK4 = (1 << (W * LANES)) - 1
EXT_BARRETT = Barrett(barrett_bits(EXT_K + EXT_PRODUCT))


def ext_mul_ops() -> list:
    """(a b -- a*b) for lanes < 2**35; result lanes < 4P."""
    return ["MUL", "DUP", EXT_MASK4, "AND", "SWAP", W * LANES, "RSHIFT", NBETA_ABS, "MUL", "SWAP", EXT_K4, "ADD",
            "SWAP", "SUB"] + EXT_BARRETT.ops()


CANON_C2 = pack([(1 << 33) - 2 * P] * LANES)
CANON_C1 = pack([(1 << 32) - P] * LANES)
LANE_ONES = pack([1] * LANES)


def canon_ops() -> list:
    """(x -- canonical x) for lanes < 4P: subtract 2P where lane >= 2P, then P where lane >= P."""
    return ["DUP", CANON_C2, "ADD", 33, "RSHIFT", LANE_ONES, "AND", 2 * P, "MUL", "SUB",
            "DUP", CANON_C1, "ADD", 32, "RSHIFT", LANE_ONES, "AND", P, "MUL", "SUB"]


ZERO8 = bytes(8)


def spread_ops() -> list:
    """(s off -- packed) for the 16 bytes of s at off, four little-endian words:
    w0 | 0^8 | w1 | 0^8 | w2 | 0^8 | w3."""
    return [16, "SUBSTR", "DUP", 0, 4, "SUBSTR", ZERO8, "CAT", "OVER", 4, 4, "SUBSTR", "CAT", ZERO8, "CAT",
            "OVER", 8, 4, "SUBSTR", "CAT", ZERO8, "CAT", "SWAP", 12, 4, "SUBSTR", "CAT"]
