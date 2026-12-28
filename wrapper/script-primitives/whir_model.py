"""Proven-soundness and Script-weight model for a WHIR-based final proof layer in Tapleaf 0xC2.

Soundness: re-implemented from the formulas of the Ethereum Foundation's soundcalc (SWIRL/WHIR calculator,
snapshot 2026-10-30), not copied code. Regimes: unique decoding (UDR), proven, and Johnson bound with multiplicity
m (JBR), which rests on a theorem published with a proof outline (wrapper/SECURITY.md). `check()` reproduces
soundcalc's published OpenVM 2 root numbers.

Weight: proof bytes as witness (1 WU each) + item prefixes + script bytes; varops from BIP 440 v0.3.0 unit costs
and the measured/estimated field kernels of projects/gsr-script-proofs. Labels: measured, cited, estimated.

The code is unchanged from an earlier study of 2026-11-14 (gsr-script-wrap, unpublished). The wrapper's parameter searches
(last_stage.py, wrapper.py) use its soundness and weight functions; the commands below belong to that study.

    python3 -I whir_model.py check     # validation against published numbers
    python3 -I whir_model.py sweep     # results/sweep.json and a table
    python3 -I whir_model.py scenarios # results/scenarios.json: full verifier weights for design options
"""
from __future__ import annotations

import itertools
import json
import math
import sys
from dataclasses import dataclass, replace
from pathlib import Path

ROOT = Path(__file__).resolve().parent
INF = float("inf")


# ------------------------------------------------------------------ fields
@dataclass(frozen=True)
class Field:
    name: str
    p_bits: float          # log2 of the base prime
    ext: int               # extension degree used for challenges
    base_bytes: int
    mul_varops: int        # one challenge-field multiplication in Script
    mul_label: str

    @property
    def F(self): return self.p_bits * self.ext          # log2 |challenge field|
    @property
    def ext_bytes(self): return self.base_bytes * self.ext


def _bip440_modmul(nbytes: int) -> int:
    """OP_MUL n x n then OP_MOD 2n / n, BIP 440 v0.3.0 (cited: bips/bip-0440, bip-0441)."""
    W = lambda n: 8 * math.ceil(n / 8)
    read = lambda n: 350 + 2 * W(n)
    write = lambda n: 800 + 7 * W(n)
    mul = 300 + 2 * read(nbytes) + (700 + W(nbytes) + 18 * W(nbytes) + W(nbytes) ** 2) + write(2 * W(nbytes))
    q = max(0, W(2 * nbytes) - W(nbytes))
    mod = 300 + read(2 * nbytes) + read(nbytes) + (1150 + 60 * q + 11 * W(nbytes) + q * W(nbytes))
    return mul + mod


NATIVE_GLUE = 3.0   # estimated: pushes of the modulus, stack moves and adds around one native modmul
FIELDS = {f.name: f for f in [
    Field("BabyBear^4", 30.906, 4, 4, 85_268, "measured packed kernel via macro (VERIFIER_SIZE C3)"),
    # measured ratios to the BabyBear^4 kernel (kernel5.py): x^5 = 2 over BabyBear 0.984, x^5 = x + 16 over
    # KoalaBear 1.176; the fold of the high lanes is additions only in both
    Field("BabyBear^5", 30.906, 5, 4, round(85_268 * 0.984), "measured kernel ratio (kernel5.py), x^5 = 2"),
    Field("KoalaBear^5", 30.989, 5, 4, round(85_268 * 1.176), "measured kernel ratio (kernel5.py), x^5 = x + 16"),
    Field("KoalaBear^6", 30.989, 6, 4, 170_000, "estimated (gsr-script-proofs model.py)"),
    Field("Goldilocks^3", 64.0, 3, 8, 130_000, "estimated (gsr-script-proofs model.py)"),
    Field("prime160", 160.0, 1, 20, round(_bip440_modmul(20) * NATIVE_GLUE), "BIP 440 formulas x glue (estimated)"),
    Field("prime192", 192.0, 1, 24, round(_bip440_modmul(24) * NATIVE_GLUE), "BIP 440 formulas x glue (estimated)"),
    Field("prime256", 254.0, 1, 32, round(_bip440_modmul(32) * NATIVE_GLUE), "BIP 440 formulas x glue (estimated)"),
]}


# ------------------------------------------------------------------ soundness (soundcalc SWIRL/WHIR formulas)
def pow_bits(b: float) -> float:
    return float(b)        # soundcalc: -log2((floor(p/2^b)+1)/p), equal to b to within 1e-6 for these fields


def combine(x: float, y: float) -> float:
    if x == INF: return y
    if y == INF: return x
    return -math.log2(2.0 ** -x + 2.0 ** -y)


def prox_gap(F: float, d: float, r: float, batch: int, m: int | None):
    """(bits, log2 list size) of the proximity-gap error for a code of log-degree d and log inverse rate r.
    m = None: unique decoding. Else Johnson regime with multiplicity m (BCHKS25 Thm 4.2 as coded in soundcalc)."""
    if batch <= 1:
        bits_batch = 0.0
    else:
        bits_batch = math.log2(batch - 1)
    if m is None:
        return (INF if batch <= 1 else F - bits_batch - d - r), 0.0
    rho = 2.0 ** -r
    s = math.sqrt(rho)
    eta = s / (2 * m)
    gamma = 1 - s - eta
    if gamma <= 0:
        return -INF, 0.0
    lm = math.log2(m + 0.5)
    dx = lm + d + r / 2
    dy = lm + r / 2
    dz = max(dy, 2 * lm - math.log2(3) + r)
    g = math.log2(gamma * 2.0 ** (d + r) + 1)
    A = math.log2(2.0 ** (1 + dx + 2 * dy + dz) + 2.0 ** (dy + g))
    a = math.ceil(2.0 ** max(A, 0))
    return (INF if batch <= 1 else F - bits_batch - math.log2(a)), dy


def agreement(r: float, m: int | None) -> float:
    rho = 2.0 ** -r
    return (1 + rho) / 2 if m is None else min(1.0, math.sqrt(rho) * (1 + 1 / (2 * m)))


@dataclass(frozen=True)
class Whir:
    field: Field
    H: int                         # log2 of the committed (stacked) polynomial length
    log_blowup: int
    ks: tuple                      # folding factor per round
    queries: tuple                 # queries per round
    ms: tuple                      # multiplicity per round (None = unique decoding)
    w: int = 1                     # stacked width (columns per leaf row)
    fold_pow: int = 20
    query_pow: int | tuple = 20    # one for every round, or each round's
    mu_pow: int = 20
    ood_samples: int = 1

    def rounds(self):
        d, r = self.H, self.log_blowup
        out = []
        for i, k in enumerate(self.ks):
            out.append(dict(i=i, d=d, r=r, k=k, depth=d + r - k, q=self.queries[i], m=self.ms[i]))
            d, r = d - k, r + (k - 1)
        return out, d   # d = log2 final polynomial length

    def qpow(self, i: int) -> int:
        return self.query_pow[i] if isinstance(self.query_pow, tuple) else self.query_pow

    def security(self) -> dict:
        F = self.field.F
        rs, _ = self.rounds()
        comp = {}
        if self.w > 1:
            comp["mu_batching"] = prox_gap(F, self.H, self.log_blowup, self.w, self.ms[0])[0] + pow_bits(self.mu_pow)
        fold, shift, ood, pg_min, query_min = [], [], [], INF, INF
        for j, rd in enumerate(rs):
            L_round = prox_gap(F, rd["d"] - 1, rd["r"], 2, rd["m"])[1]
            d = rd["d"]
            for _ in range(rd["k"]):
                d -= 1
                pg = prox_gap(F, d, rd["r"], 2, rd["m"])[0] + pow_bits(self.fold_pow)
                sc = F - math.log2(3) - L_round + pow_bits(self.fold_pow)
                pg_min = min(pg_min, pg)
                fold.append(combine(sc, pg))
            d_post = rd["d"] - rd["k"]
            m_next = rs[j + 1]["m"] if j + 1 < len(rs) else rd["m"]
            L_next = prox_gap(F, d_post, rd["r"] + rd["k"] - 1, 2, m_next)[1]
            qb = -rd["q"] * math.log2(agreement(rd["r"], rd["m"])) + pow_bits(self.qpow(j))
            query_min = min(query_min, qb)
            gamma = F - math.log2(rd["q"] + self.ood_samples) - L_next
            shift.append(combine(qb, gamma))
            if j + 1 < len(rs):
                ood.append(self.ood_samples * (F - d_post + 1) - 2 * L_next)
        comp.update(fold_rbr=min(fold), proximity_gaps=pg_min, query=query_min, shift_rbr=min(shift),
                    ood_rbr=min(ood) if ood else INF)
        comp["total"] = min(comp.values())
        return comp


# ------------------------------------------------------------------ proof bytes
def siblings_expected(depth: int, q: int) -> float:
    """Expected sibling digests of a multiproof for q openings (soundcalc formula)."""
    return sum(2 ** d * ((1 - 2.0 ** -d) ** q - (1 - 2.0 ** (1 - d)) ** q) for d in range(1, depth + 1))


def paths_capped(depth: int, q: int, digest: int):
    """Plain per-query paths under a Merkle cap of 2^c nodes, c chosen to minimise bytes (as today's verifier)."""
    best = min(range(0, depth + 1), key=lambda c: 2 ** c * digest + q * (depth - c) * digest)
    return 2 ** best * digest + q * (depth - best) * digest, best


def proof_bytes(wh: Whir, digest: int, multiproof: bool = False, trees0: int = 1) -> dict:
    f = wh.field
    b, e = f.base_bytes, f.ext_bytes
    rs, d_final = wh.rounds()
    out = dict(leaves=0, paths=0, caps=0, sumcheck=0, ood=0, final=0, pow=0, items=0, prefix=0)
    for rd in rs:
        leaf = 2 ** rd["k"] * (wh.w * b if rd["i"] == 0 else e)
        ntree = trees0 if rd["i"] == 0 else 1
        out["leaves"] += rd["q"] * leaf * ntree
        if multiproof:
            out["paths"] += siblings_expected(rd["depth"], rd["q"]) * digest * ntree
            out["caps"] += digest * ntree
            out["items"] += (rd["q"] + 1) * ntree
            out["prefix"] += (rd["q"] * (1 if leaf < 253 else 3) + 3) * ntree
        else:
            total, c = paths_capped(rd["depth"], rd["q"], digest)
            out["caps"] += 2 ** c * digest * ntree
            out["paths"] += (total - 2 ** c * digest) * ntree
            out["items"] += 2 * rd["q"] * ntree + ntree
            out["prefix"] += (rd["q"] * ((1 if leaf < 253 else 3) + (1 if (rd["depth"] - c) * digest < 253 else 3)) + 3) * ntree
    n_w = sum(wh.ks)
    out["sumcheck"] = 2 * n_w * e                        # two challenge-field elements per sumcheck round
    out["ood"] = (len(rs) - 1) * wh.ood_samples * e
    out["final"] = 2 ** d_final * e
    out["pow"] = 8 * ((n_w if wh.fold_pow else 0) + sum(1 for i in range(len(rs)) if wh.qpow(i)) + (1 if wh.w > 1 and wh.mu_pow else 0))
    out["items"] += 6
    out["prefix"] += 12
    out["total"] = sum(v for k, v in out.items() if k not in ("items",))
    return {k: round(v) for k, v in out.items()}


# ------------------------------------------------------------------ varops (estimated)
def hash_cost(n): return 50 + 40 * (64 * math.ceil((n + 9) / 64))          # cited: BIP 440 HASH(n)
MERKLE_LEVEL_EXTRA = 3_700     # estimated in gsr-script-proofs: OP_CAT, direction bit, IF/SWAP per level
TRUNC_OP = 1_450               # estimated there: one OP_LEFT per truncated digest
PARSE_PER_WORD = 3_000         # estimated there: range check of one base-field word
GLUE = 1.4                     # measured there: 1.31 kernel-to-verifier glue x 1.05 compression
VAROPS_MEASURED = 1.12         # measured (whir_script.py, three parameter sets): 1.03 to 1.12 times this estimate
TX_OVERHEAD = 660              # measured there: weight of the 1-input, 1-output spend beyond proof and script


def varops(wh: Whir, digest: int) -> dict:
    f = wh.field
    b, e = f.base_bytes, f.ext_bytes
    rs, d_final = wh.rounds()
    mul = f.mul_varops
    base_mul = mul if f.ext == 1 else mul * 0.45          # estimated: base x extension multiply
    level = hash_cost(2 * digest) + MERKLE_LEVEL_EXTRA + (TRUNC_OP if digest < 32 else 0)
    hashing = arith = parse = 0.0
    for rd in rs:
        leaf_elems = 2 ** rd["k"] * (wh.w if rd["i"] == 0 else 1)
        leaf_bytes = leaf_elems * (b if rd["i"] == 0 else e)
        words = leaf_bytes / (4 if f.ext > 1 else b)
        _, c = paths_capped(rd["depth"], rd["q"], digest)
        hashing += rd["q"] * (hash_cost(leaf_bytes) + 2_000 + (rd["depth"] - c) * level)
        parse += rd["q"] * words * PARSE_PER_WORD
        # later rounds fold extension leaves word by word, so the cost follows the element's word count, not the
        # multiply kernel: measured 1.19 to 1.35 times for degree 5 against degree 4 (whir_script.py, h18e to h22e)
        ext_fold = mul * max(1.0, f.ext / 4) ** 1.25
        fold = (2 ** rd["k"] - 1) * (base_mul if rd["i"] == 0 else ext_fold) * (wh.w if rd["i"] == 0 else 1)
        weight_eval = (rd["d"] - rd["k"]) * mul           # eq-weight of the query point at the final point
        arith += rd["q"] * (fold + weight_eval)
    arith += sum(wh.ks) * 8 * mul                         # sumcheck round checks
    arith += 2 ** d_final * mul + wh.H * 3 * mul          # final polynomial evaluation, final weight check
    total = (hashing + parse + arith) * GLUE * VAROPS_MEASURED
    return dict(hashing=round(hashing), parse=round(parse), arith=round(arith), total=round(total),
                floor_wu=round((total + 500_000) / 10_000))


# ------------------------------------------------------------------ parameter choice
CAP_MARGIN = 0.95   # conjectured rule: 0.95 r bits per query (capacity minus a 5% margin; assumption)


def design(field: Field, H: int, log_blowup: int, k0: int, k: int, lam: int, proven: str = "JBR",
           fold_pow: int = 20, query_pow: int = 28, final_log: int = 6, w: int = 1, max_m: int = 64,
           ood_samples: int | None = None, conj_lam: int | None = None):
    if ood_samples is None:
        for o in (1, 2, 3):
            d = design(field, H, log_blowup, k0, k, lam, proven, fold_pow, query_pow, final_log, w, max_m, o, conj_lam)
            if d is not None:
                return d
        return None
    """Fewest queries per round reaching lam bits. Per round, the largest multiplicity m <= max_m that keeps the
    field-size terms (proximity gaps, OOD, shift) at lam; None if no m does."""
    ks, d = [], H
    while d > final_log:
        kk = min(k0 if not ks else k, d - final_log)
        ks.append(kk)
        d -= kk
    ks = tuple(ks)
    n = len(ks)
    cands = [None] if proven == "UDR" else [m for m in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64) if m <= max_m]

    def build(ms):
        r, qs = log_blowup, []
        for i, kk in enumerate(ks):
            a = agreement(r, ms[i])
            if a >= 1:
                return None
            q = max(1, math.ceil((lam - query_pow) / -math.log2(a)))
            if conj_lam is not None:   # extra queries so the conjectured count reaches conj_lam
                q = max(q, math.ceil((conj_lam - query_pow) / (CAP_MARGIN * r)))
            qs.append(q)
            r += kk - 1
        return Whir(field, H, log_blowup, ks, tuple(qs), tuple(ms), w=w, fold_pow=fold_pow, query_pow=query_pow,
                    mu_pow=fold_pow, ood_samples=ood_samples)

    ms = [cands[0]] * n
    wh = build(ms)
    if wh is None or wh.security()["total"] < lam:
        return None
    for i in range(n):                 # raise m round by round while the whole proof stays at lam
        for m in cands[1:]:
            trial = build(ms[:i] + [m] + ms[i + 1:])
            if trial is not None and trial.security()["total"] >= lam:
                ms[i] = m
            else:
                break
    return build(ms)


def script_weight(wh: Whir, digest: int, script_bytes: int, extra_proof: int = 0, multiproof=False, trees0=1) -> dict:
    pb = proof_bytes(wh, digest, multiproof, trees0)
    v = varops(wh, digest)
    weight = pb["total"] + extra_proof + script_bytes + TX_OVERHEAD
    return dict(weight=weight, funded=max(weight, v["floor_wu"]), proof=pb["total"] + extra_proof, script=script_bytes,
                varops=v["total"], floor_wu=v["floor_wu"], breakdown=pb)


# ------------------------------------------------------------------ universal Plonk argument (plonk.py)
PLONK_TREES, PLONK_DEG, PLONK_EVALS = 3, 8, 15   # round-0 trees; constraint sumcheck degree; column values at x*
PLONK_SCRIPT = 8_700    # measured: the whole verifier (WHIR + argument) compresses to 7.5 to 8.7 kB at three sizes


def plonk_extras(mu: int, e: int) -> int:
    """Proof bytes of the argument beyond the three-tree WHIR opening: mu sumcheck messages of 8 coefficients,
    15 column values, two grinding nonces, and one length prefix per item."""
    return mu * PLONK_DEG * e + PLONK_EVALS * e + 16 + mu + 3


def plonk_security(wh: Whir, grind: float) -> dict:
    """Estimated: error terms of the argument's own rounds for 2^(H-3) gates, soundcalc-style. Each challenge's
    error is multiplied by the list size of the round-0 code (Johnson regime), taken once for the three trees
    together (assumption: the list of the interleaved code). Grinding protects the two terms that would
    otherwise fall below the target: the wiring challenges and the challenge that combines the trees."""
    F, mu = wh.field.F, wh.H - 3
    gap, L = prox_gap(F, wh.H, wh.log_blowup, PLONK_TREES, wh.ms[0])
    out = dict(
        wiring=F - (math.log2(12) + mu) - L + grind,        # logup identity and nonzero denominators, 12n / |F|
        zerocheck=F - math.log2(mu) - L,                    # eq(tau, x) over mu variables
        sumcheck=F - math.log2(PLONK_DEG) - L,              # per round, degree 8
        slot=F - math.log2(3) - L,                          # 3-variable slot point
        tree_batching=gap + grind)
    out["total"] = min(out.values())
    return out


def plonk_weight(field: Field, mu: int, blowups, lam: int = 100, digest: int = 26, grind: int = 28):
    """Estimated weight of the universal verifier for 2^mu gates: the smallest WHIR design for three round-0
    trees whose multiplicities also keep the tree-combining term at lam (design() sees it as a width-3 batch)."""
    best = None
    for r, k0, k in itertools.product(blowups, (2, 3, 4, 5), (3, 4, 5)):
        d = design(field, mu + 3, r, k0, k, lam, query_pow=28, fold_pow=grind, w=PLONK_TREES)
        if d is None:
            continue
        d = replace(d, w=1)
        if plonk_security(d, grind)["total"] < lam:
            continue
        pb = proof_bytes(d, digest, trees0=PLONK_TREES)["total"]
        if best is None or pb < best[0]:
            best = (pb, d)
    if best is None:
        return None
    pb, d = best
    sec = plonk_security(d, grind)
    weight = pb + plonk_extras(mu, field.ext_bytes) + PLONK_SCRIPT + TX_OVERHEAD
    return dict(mu=mu, log_blowup=d.log_blowup, ks=d.ks, queries=d.queries, ms=d.ms, weight=weight, pcs_proof=pb,
                whir_bits=round(d.security()["total"], 1), argument_bits={k: round(v, 1) for k, v in sec.items()})


def best_multiplicities(field: Field, p: dict, trees: int = 1, grind: int = 28):
    """For a measured parameter set (queries fixed): the multiplicities giving the most proven bits at full
    grinding, with the tree-combining term when several round-0 trees are opened. Returns (bits, Whir)."""
    cands = (1, 2, 3, 4, 6, 8, 12, 16, 24, 32)
    best = None
    for ms in itertools.product(cands, repeat=len(p["ks"])):
        wh = Whir(field, p["m"], p["log_blowup"], tuple(p["ks"]), tuple(p["queries"]), ms, w=trees,
                  fold_pow=grind, query_pow=grind, mu_pow=grind, ood_samples=p["ood"])
        bits = wh.security()["total"]
        if best is None or bits > best[0]:
            best = (bits, replace(wh, w=1))
    return best


# ------------------------------------------------------------------ validation
def check():
    ok = True
    # 1. soundcalc report, OpenVM 2.0.0 root: BabyBear^4, H = 20, blowup 2^4, k = 4, m = 1, queries [57, 28, 19],
    #    PoW 20/20/20, w_stack 18. Published: total 100, whir_query 100, proximity_gaps 105, fold_rbr 105,
    #    ood_rbr 100, shift_rbr 100, mu_batching 107.
    wh = Whir(FIELDS["BabyBear^4"], 20, 4, (4, 4, 4), (57, 28, 19), (1, 1, 1), w=18)
    s = {k: math.floor(v) for k, v in wh.security().items()}
    want = dict(query=100, proximity_gaps=105, fold_rbr=105, ood_rbr=100, shift_rbr=100, mu_batching=107, total=100)
    print("OpenVM 2 root   model", s)
    print("            published", want)
    ok &= all(s[k] == v for k, v in want.items())
    # the minimal query counts for 100 bits at m = 1 must come out as published
    qs = design(FIELDS["BabyBear^4"], 20, 4, 4, 4, 100, query_pow=20, final_log=8, w=18, max_m=1).queries
    print("  minimal queries", qs, "published (57, 28, 19)")
    ok &= qs == (57, 28, 19)
    # WHIR part of the published 270 KiB proof, soundcalc's serialization: 2 trees in round 0, 32 B digests
    pb = proof_bytes(wh, 32, trees0=2)
    print("  WHIR bytes (2 round-0 trees, capped paths)", pb["total"], "; soundcalc plain-path count ~182,800")

    # 2. PSE / ethresear.ch 2026-05: KoalaBear^5, 2^22, blowup 2^4, k = 4, PoW 28, 100-bit Johnson, 20 B digests,
    #    four query phases, first-round domain reduction 2^3 (not modelled: we halve). Published calldata 54,436 B.
    best = None
    for m in (1, 2, 3, 4, 6, 8, 12, 16):
        d = design(FIELDS["KoalaBear^5"], 22, 4, 4, 4, 100, query_pow=28, fold_pow=28, max_m=m)
        if d:
            pb = proof_bytes(d, 20, multiproof=True)
            best = (m, d.queries, d.ms, pb["total"])
            print(f"PSE config, max m {m:2d}: queries {d.queries} ms {d.ms} multiproof bytes {pb['total']}"
                  f" capped-path bytes {proof_bytes(d, 20)['total']}")
    print("            published 54,436 B (query counts and m not stated)")

    # 3. The Script verifier measured on real proofs (whir_script.py): proof bytes and varops against this model.
    #    The challenge field is the one the results file records ("ext"; degree 4 where an older file has none):
    #    h18, h20, h22 over BabyBear^4 and h18e, h20e, h22e over BabyBear^5.
    def measured_field(p):
        return FIELDS[{4: "BabyBear^4", 5: "BabyBear^5"}[p.get("ext", 4)]]

    for path in sorted((ROOT / "results").glob("whir_script-h[0-9][0-9]*.json")):
        r = json.loads(path.read_text())
        p = r["params"]
        bits, wh = best_multiplicities(measured_field(p), p)
        pb, v = proof_bytes(wh, p["digest"]), varops(wh, p["digest"])
        print(f"  {r['preset']}: {bits:.1f} proven bits at 28-bit grinding, multiplicities {wh.ms}")
        sp = r["compressed_spend"]
        print(f"measured {r['preset']}: proof {r['proof_bytes']} B (model {pb['total'] - pb['prefix']}), script "
              f"{r['script']['compressed']} B, weight {sp['transaction_weight']} WU (model "
              f"{pb['total'] + r['script']['compressed'] + TX_OVERHEAD}), varops {sp['varops']:,} (model {v['total']:,})")
        row = {"100 proven bits": bits >= 100,
               "proof bytes within 1% of the model": abs(r["proof_bytes"] - (pb["total"] - pb["prefix"])) < 0.01 * r["proof_bytes"],
               "weight within 1% of the model": abs(sp["transaction_weight"] - (pb["total"] + r["script"]["compressed"] + TX_OVERHEAD)) < 0.01 * sp["transaction_weight"],
               "varops between 85% and 100% of the model": 0.85 * v["total"] < sp["varops"] <= v["total"]}
        for what, good in row.items():
            if not good:
                print(f"  FAIL {r['preset']}: {what}")
        ok &= all(row.values())
    # 4. The universal Plonk verifier measured on real proofs: three round-0 trees and the argument's own bytes.
    #    p15, p17, p19 over BabyBear^4 and p15e, p17e, p19e over BabyBear^5.
    for path in sorted((ROOT / "results").glob("whir_script-p[0-9][0-9]*.json")):
        r = json.loads(path.read_text())
        p = r["params"]
        field = measured_field(p)
        bits, wh = best_multiplicities(field, p, PLONK_TREES)
        arg = plonk_security(wh, 28)
        print(f"  {r['preset']}: {bits:.1f} proven bits for the opening of three trees at 28-bit grinding, "
              f"multiplicities {wh.ms}; the argument's own rounds {arg['total']:.1f} "
              f"(wiring {arg['wiring']:.1f}, sumcheck {arg['sumcheck']:.1f})")
        pb = proof_bytes(wh, p["digest"], trees0=PLONK_TREES)
        # the helper is one column per coefficient: one more column value than PLONK_EVALS for degree 5
        ex = plonk_extras(p["m"] - 3, field.ext_bytes) + (field.ext - 4) * field.ext_bytes
        sp = r["compressed_spend"]
        model_w = pb["total"] + ex + r["script"]["compressed"] + TX_OVERHEAD
        print(f"measured {r['preset']}: proof {r['proof_bytes']} B (model {pb['total'] - pb['prefix'] + ex - p['m']}), "
              f"script {r['script']['compressed']} B, weight {sp['transaction_weight']} WU (model {model_w}), "
              f"varops {sp['varops']:,} ({100 * sp['varops'] / sp['budget']:.0f}% of budget)")
        row = {"100 proven bits": bits >= 100 and arg["total"] >= 100,
               "weight within 1% of the model": abs(sp["transaction_weight"] - model_w) < 0.01 * sp["transaction_weight"],
               "varops within the budget": sp["varops"] < sp["budget"]}
        for what, good in row.items():
            if not good:
                print(f"  FAIL {r['preset']}: {what}")
        ok &= all(row.values())
    print("check", "PASS" if ok else "FAIL")
    return ok


# ------------------------------------------------------------------ sweep
def sweep():
    rows = []
    for fname, H, r, k0, k, lam, digest, qpow in itertools.product(
            FIELDS, (18, 20, 22, 24, 26), (3, 4, 5, 6, 7, 8), (2, 3, 4, 5), (3, 4, 5), (100, 128), (26, 32), (20, 28, 32)):
        if (lam == 128) != (digest == 32):
            continue                                   # 26 B digests: 104-bit collisions; 32 B for 128
        f = FIELDS[fname]
        wh = design(f, H, r, k0, k, lam, query_pow=qpow, fold_pow=qpow)
        if wh is None:
            continue
        pb = proof_bytes(wh, digest)
        v = varops(wh, digest)
        rows.append(dict(field=fname, H=H, log_blowup=r, k0=k0, k=k, lam=lam, digest=digest, pow=qpow,
                         queries=wh.queries, ms=wh.ms, proof=pb["total"], varops=v["total"], floor_wu=v["floor_wu"],
                         security=round(wh.security()["total"], 1), breakdown=pb))
    return rows


def main(argv):
    cmd = argv[1] if len(argv) > 1 else "check"
    if cmd == "check":
        sys.exit(0 if check() else 1)
    if cmd == "sweep":
        rows = sweep()
        (ROOT / "results").mkdir(exist_ok=True)
        (ROOT / "results" / "sweep.json").write_text(json.dumps(rows, indent=1) + "\n")
        for lam in (100, 128):
            print(f"\n== {lam}-bit proven, smallest proof per field and size (proof bytes incl. item prefixes)")
            for H in (18, 22, 26):
                for fname in FIELDS:
                    c = [x for x in rows if x["lam"] == lam and x["H"] == H and x["field"] == fname]
                    if not c:
                        print(f"H={H} {fname:13s} infeasible")
                        continue
                    b = min(c, key=lambda x: max(x["proof"], x["floor_wu"]))
                    print(f"H={H} {fname:13s} proof {b['proof']:7d} B  varops floor {b['floor_wu']:6d} WU  blowup 2^{b['log_blowup']} "
                          f"k0={b['k0']} k={b['k']} pow={b['pow']} q={b['queries']} m={b['ms']}")
        return
    if cmd == "scenarios":
        return run_scenarios()
    if cmd == "plonk":
        rows = {}
        for fname in ("BabyBear^4", "BabyBear^5"):
            for blow in ((4,), (6,), (8,)):
                for mu in (15, 17, 19, 21, 23):
                    w = plonk_weight(FIELDS[fname], mu, blow)
                    rows[f"{fname} 2^{mu} gates blowup 2^{blow[0]}"] = w
                    if w is None:
                        print(f"{fname:12s} 2^{mu} gates, blowup 2^{blow[0]}: infeasible")
                        continue
                    a = w["argument_bits"]
                    print(f"{fname:12s} 2^{mu} gates, blowup 2^{blow[0]}: {w['weight']:7d} WU  q={w['queries']} m={w['ms']} "
                          f"WHIR {w['whir_bits']} bits, argument {a['total']} (wiring {a['wiring']}, trees {a['tree_batching']}, "
                          f"sumcheck {a['sumcheck']})")
        (ROOT / "results" / "plonk_model.json").write_text(json.dumps(rows, indent=1) + "\n")
        return
    raise SystemExit(__doc__)


# ------------------------------------------------------------------ scenarios (design options; estimates)
PROTO_SCRIPT = 6_800    # measured: the complete WHIR verifier (sumcheck, Merkle, grinding, final checks) compresses
                        # to 5,588 to 6,721 B at three 100-bit parameter sets (whir_script.py); BabyBear^4 kernels
R0_CIRCUIT_SCRIPT = 68_740   # estimated split in gsr-script-proofs: RISC Zero circuit-specific script (643 taps, 12,359 steps)


def best_design(field, H, blowups, lam, digest, conj_lam=None, trees0=1, **kw):
    best = None
    for r, k0, k in itertools.product(blowups, (2, 3, 4, 5), (3, 4, 5)):
        d = design(field, H, r, k0, k, lam, query_pow=28, fold_pow=28, conj_lam=conj_lam, **kw)
        if d is None:
            continue
        pb = proof_bytes(d, digest, trees0=trees0)["total"]
        if best is None or pb < best[0]:
            best = (pb, d)
    return best


def scenarios():
    F = FIELDS
    out = {}

    def row(name, field, H, blowups, extras, script, lam=100, digest=26, conj_lam=None, trees0=1, note=""):
        b = best_design(F[field], H, blowups, lam, digest, conj_lam, trees0)
        if b is None:
            out[name] = dict(infeasible=True, note=note)
            return
        pb, d = b
        v = varops(d, digest)
        weight = pb + extras + script + TX_OVERHEAD
        out[name] = dict(field=field, H=H, log_blowup=d.log_blowup, ks=d.ks, queries=d.queries, ms=d.ms,
                         ood_samples=d.ood_samples, pcs_proof=pb, piop_extras=extras, script=script, weight=weight,
                         varops_floor_wu=v["floor_wu"], funded=max(weight, v["floor_wu"]),
                         proven_bits=round(d.security()["total"], 1), note=note)

    e4, e5 = 16, 20
    # A: RISC Zero's recursion circuit unchanged (179 columns x 2^18 rows, 643 taps), committed as one stacked
    #    polynomial of 2^26 cells. Extras: 643 opening claims, zerocheck (18 rounds x 6), stacking sumcheck (26 x 2).
    ex_a = lambda e: 643 * e + 18 * 6 * e + 26 * 2 * e
    row("A  R0 circuit, stacked WHIR, BabyBear^4, blowup <= 2^4", "BabyBear^4", 26, (3, 4), ex_a(e4),
        R0_CIRCUIT_SCRIPT + PROTO_SCRIPT, note="same circuit and field as today; new prover and verifier")
    # B: narrow wrapper as in gsr-script-proofs' hypothetical row (1/16 of the cells, quarter width):
    #    45 columns x 2^16 rows = 2^22 cells, 161 taps, circuit script 68,740 / 4.
    ex_b = lambda e: 161 * e + 16 * 6 * e + 22 * 2 * e
    for fld, e in (("BabyBear^4", e4), ("BabyBear^5", e5)):
        row(f"B  narrow wrapper 2^22 cells, {fld}, blowup <= 2^6", fld, 22, (4, 5, 6), ex_b(e),
            R0_CIRCUIT_SCRIPT // 4 + PROTO_SCRIPT, note="circuit shape is an assumption, not a measured circuit")
    row("B' narrow wrapper 2^20 cells, BabyBear^5, blowup <= 2^8", "BabyBear^5", 20, (4, 5, 6, 7, 8), ex_b(e5),
        R0_CIRCUIT_SCRIPT // 4 + PROTO_SCRIPT, note="smaller wrapper, more prover work")
    # C: the universal verifier of plonk.py (measured at 2^15 to 2^19 gates): the circuit is a third committed
    #    polynomial, the script is the same for every circuit of a size. Gate counts of a real wrapper are assumed.
    for fld, mu, blow in (("BabyBear^4", 19, (4, 5, 6)), ("BabyBear^4", 23, (4, 5, 6)), ("BabyBear^5", 23, (4, 5, 6, 7, 8))):
        w = plonk_weight(F[fld], mu, blow)
        name = f"C  universal Plonk, 2^{mu} gates, {fld}, blowup <= 2^{blow[-1]}"
        if w is None:
            out[name] = dict(infeasible=True)
            continue
        d = Whir(F[fld], mu + 3, w["log_blowup"], w["ks"], w["queries"], w["ms"], fold_pow=28, query_pow=28)
        ex = plonk_extras(mu, F[fld].ext_bytes)
        out[name] = dict(field=fld, H=mu + 3, log_blowup=w["log_blowup"], ks=w["ks"], queries=w["queries"], ms=w["ms"],
                         ood_samples=2, pcs_proof=w["pcs_proof"], piop_extras=ex, script=PLONK_SCRIPT, weight=w["weight"],
                         varops_floor_wu=varops(d, 26)["floor_wu"], funded=w["weight"],
                         proven_bits=min(w["whir_bits"], w["argument_bits"]["total"]),
                         note="script fixed for any circuit; gate count of a real wrapper is an assumption")
    # conjectured variants of B (BabyBear^5)
    row("B  proven 80 + conjectured 100", "BabyBear^5", 22, (4, 5, 6), ex_b(e5),
        R0_CIRCUIT_SCRIPT // 4 + PROTO_SCRIPT, lam=80, conj_lam=100)
    row("B  proven 64 + conjectured 100", "BabyBear^5", 22, (4, 5, 6), ex_b(e5),
        R0_CIRCUIT_SCRIPT // 4 + PROTO_SCRIPT, lam=64, conj_lam=100)
    row("B  proven 128 (32 B digests)", "KoalaBear^6", 22, (4, 5, 6), ex_b(24),
        R0_CIRCUIT_SCRIPT // 4 + PROTO_SCRIPT, lam=128, digest=32)
    return out


def run_scenarios():
    res = scenarios()
    (ROOT / "results").mkdir(exist_ok=True)
    (ROOT / "results" / "scenarios.json").write_text(json.dumps(res, indent=1) + "\n")
    for k, v in res.items():
        if v.get("infeasible"):
            print(f"{k:72s} infeasible")
            continue
        print(f"{k:72s} weight {v['weight']:7d}  pcs {v['pcs_proof']:6d} extras {v['piop_extras']:5d} script {v['script']:5d} "
              f"floor {v['varops_floor_wu']:5d}  2^{v['log_blowup']} q={v['queries']} m={v['ms']} ood={v['ood_samples']} proven={v['proven_bits']}")


if __name__ == "__main__":
    main(sys.argv)
