"""Prover-side witness preparation: split a seal into the verifier's witness items and compute DEEP hints.

The split is a fixed re-chunking of the seal (every seal word lands in exactly one item, in order), so the Script
checks each item's exact size and exact consumption of the stack instead of re-parsing the seal. A commitment digest
is 32 bytes in the seal, zero after the first `reference.DIGEST`; the items hold only those first bytes. The
witness then leaves out each FRI row's queried element (`fri_row`).
"""
import struct

import babybear as bb
import reference as ref

PO2 = 18  # log2 of the trace length the verifier accepts
DOMAIN_PO2 = PO2 + ref.LOG_INV_RATE
TOP = 1 << ref.CAP_LOG  # nodes in every tree's top layer
TRACE_LEVELS = DOMAIN_PO2 - ref.CAP_LOG  # path digests below the top layer
FRI_DOMAIN_PO2 = [DOMAIN_PO2 - 4 * r for r in (1, 2, 3)]  # each FRI round folds by 16
FRI_LEVELS = [po2 - ref.CAP_LOG for po2 in FRI_DOMAIN_PO2]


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

    def digests(n: int) -> bytes:
        return b"".join(ref.digest(take(8)) for _ in range(n))

    s: dict = {"out": take(33), "code_top": digests(TOP), "data_top": digests(TOP), "accum_top": digests(TOP),
               "check_top": digests(TOP), "pow_deep": take(2), "coeff": take(layout.coeff_words),
               "pow_batch": take(2), "queries": []}
    for r in range(3):
        s[f"fri_top{r}"] = digests(TOP)
        s[f"pow_fold{r}"] = take(2)
    s["final"] = take(4 * 64)
    s["pow_query"] = take(2)
    for _ in range(ref.QUERIES):
        q: dict = {}
        for g in ("accum", "code", "data", "check"):
            q[g] = take(layout.rows[g])
            q[g + "_path"] = digests(TRACE_LEVELS)
        for r, levels in enumerate(FRI_LEVELS):
            q[f"fri{r}"] = take(64)
            q[f"fri{r}_path"] = digests(levels)
        s["queries"].append(q)
    if pos != len(words):
        raise ref.VerifyError("ReceiptFormatError")
    return s


def deep_hints(quots: list) -> bytes:
    """One query's DEEP quotients q_c = (tot_c - U_c(x)) / D_c(x) of the five tap combos and the check combo
    (from `reference.verify_receipt`), scaled by R: the Script checks q_c * D_c(x) == tot_c - U_c(x) over R-scaled
    (Montgomery-word) row values."""
    return b"".join(ref.words_bytes(list(bb.scale(qc, bb.R))) for qc in quots)


def fri_row(row: bytes, pos: int, r: int) -> bytes:
    """Round r's FRI row of the query at `pos` without the queried element (word 16 * lane + i is element i's
    lane): the Script computes that element itself and puts it back."""
    quot = (pos >> FRI_DOMAIN_PO2[r]) & 15
    return b"".join(row[4 * i:4 * i + 4] for i in range(64) if i % 16 != quot)
