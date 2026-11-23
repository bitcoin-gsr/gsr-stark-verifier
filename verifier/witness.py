"""Prover-side witness preparation: split a seal into the verifier's witness items and compute DEEP hints.

The split is a fixed re-chunking of the seal (every seal word lands in exactly one item, in order), so the Script
checks each item's exact size and exact consumption of the stack instead of re-parsing the seal.
"""
import struct

import babybear as bb
import reference as ref

TRACE_TOP = 32
TRACE_LEVELS = 15
FRI_LEVELS = [11, 7, 3]


class Layout:
    def __init__(self, taps: "ref.TapSet") -> None:
        self.rows = {"accum": taps.group_size(ref.GROUP_ACCUM), "code": taps.group_size(ref.GROUP_CODE),
                     "data": taps.group_size(ref.GROUP_DATA), "check": ref.CHECK_SIZE}
        self.coeff_words = 4 * (taps.num_taps + ref.CHECK_SIZE)


def split_seal(seal_bytes: bytes, layout: Layout) -> dict:
    if len(seal_bytes) % 4:
        raise ref.VerifyError("ReceiptFormatError")
    words = list(struct.unpack(f"<{len(seal_bytes) // 4}I", seal_bytes))
    pos = 0

    def take(n: int) -> bytes:
        nonlocal pos
        if pos + n > len(words):
            raise ref.VerifyError("ReceiptFormatError")
        out = ref.words_bytes(words[pos:pos + n])
        pos += n
        return out

    s: dict = {"out": take(33), "code_top": take(8 * TRACE_TOP), "data_top": take(8 * TRACE_TOP),
               "accum_top": take(8 * TRACE_TOP), "check_top": take(8 * TRACE_TOP),
               "coeff": take(layout.coeff_words), "fri_top": [], "queries": []}
    for _ in range(3):
        s["fri_top"].append(take(8 * 32))
    s["final"] = take(4 * 64)
    for _ in range(ref.QUERIES):
        q: dict = {}
        for g in ("accum", "code", "data", "check"):
            q[g] = take(layout.rows[g])
            q[g + "_path"] = take(8 * TRACE_LEVELS)
        for r, levels in enumerate(FRI_LEVELS):
            q[f"fri{r}"] = take(64)
            q[f"fri{r}_path"] = take(8 * levels)
        s["queries"].append(q)
    if pos != len(words):
        raise ref.VerifyError("ReceiptFormatError")
    return s


def deep_hints(deep: list[list]) -> list[bytes]:
    """Per query, the DEEP quotients q_c = (tot_c - U_c(x)) / D_c(x) of the five tap combos and the check combo
    (from `reference.verify_receipt`), scaled by R: the Script checks q_c * D_c(x) == tot_c - U_c(x) over R-scaled
    (Montgomery-word) row values."""
    return [b"".join(ref.words_bytes(list(bb.scale(qc, bb.R))) for qc in quots) for quots in deep]
