"""The last circuit at ZisK's real sizes: its rows and columns, the bytes it adds to the last proof, and the
multiplications the Script verifier makes for it (not for the WHIR opening); and how the last proof's multiproofs
vary in size with its query indices.

    python3 -B size.py

Nothing is proved at that size here (measure.py does that): Layout gives the rows and columns, and the verifier's
steps are run once on arbitrary values to count the products. The same count on the small system is checked
against the products the verifier makes for its proof.
"""
from __future__ import annotations

import random
import tempfile
from collections import Counter
from contextlib import contextmanager
from pathlib import Path

import argument
import bigstep
import circuit
import fast
import measure
import whir
import zisk
from circuit import Layout, Consts, Ext, clog2, constraints, public
from gl import P, ZERO, ONE, e_mul, e_scale


def layout(lam: int, blowup: int) -> Layout:
    """The layout for ZisK's last stage; the constants' commitment is a placeholder of four words that are no
    other constant of the program, as a real one's are."""
    pr = zisk.params(lam, blowup)
    return Layout(pr, bigstep.program(zisk.air(), pr, tuple(P - 2 - t for t in range(4))))


@contextmanager
def products(cnt: Counter, kind: str):
    """Counts under `kind` the extension-field products made inside, but for those with zero or one."""
    def mul(x, y):
        cnt[kind] += not {x, y} & {ZERO, ONE}
        return e_mul(x, y)
    for m in (circuit, argument, whir):
        m.e_mul = mul
    try:
        yield
    finally:
        for m in (circuit, argument, whir):
            m.e_mul = e_mul


def verifier_work(lay: Layout, cells: list = None) -> Counter:
    """Extension-field multiplications the verifier makes for the circuit (not for the WHIR opening), by step;
    "scale": products with a base-field constant. cells: the opened values of a proof, instead of arbitrary ones."""
    cnt, e = Counter(), (2, 3, 5)

    class Count(Ext):
        @staticmethod
        def mul(a, b):
            cnt["constraints"] += not {a, b} & {ZERO, ONE}
            return e_mul(a, b)
        xmul = mul
        @staticmethod
        def mulc(c, a):
            cnt["scale"] += c > 255
            return e_scale(c, a)

    this, following = argument.slots(lay)
    point = [(3 + i, 5, 7) for i in range(lay.n + clog2(lay.ncols))]
    with products(cnt, "constants"):                 # the constants' own: fold weights, the exported cells' sum
        pub = public(lay, Consts.dummy(lay))
    pub, c = pub.at(point[:lay.n])
    cnt.update({"constants": c["constants"], "scale": c["scale"]})
    cnt.update({f"public columns: {k}": c[k] for k in ("tables", "ranges", "boxes")})
    rng = random.Random(1)                           # distinct values: equal ones would make products trivial
    cells = cells or [[tuple(rng.randrange(2, P) for _ in range(3)) for _ in group] for group in (this, following)]
    rows = [argument.expand(group, vals, lay.ncols) for group, vals in zip((this, following), cells)]
    values = constraints(lay, Count, rows[0], rows[1], pub)
    with products(cnt, "combine"):
        argument.combine(e, *values)
    with products(cnt, "sumcheck"):
        for _ in range(lay.n):
            argument.next_claim(e, e, [e] * argument.D, e)
    with products(cnt, "batching"):
        pw, shift = argument.powers(lay, e)
        argument.batch(pw, this, cells[0])
        argument.e_mul(shift, argument.batch(pw, following, cells[1]))
        argument.weight_at(lay, pw, shift, point[:lay.n], point)
    return cnt


def check_count() -> str:
    """The small system, proved: verifier_work's products against those the verifier makes outside the opening."""
    air, pr, prog, vk, consts, committed, stage1, stage2, publics = bigstep.small_case()
    pf = bigstep.prove(air, pr, prog, consts, committed, stage1, stage2, publics)
    lay = Layout(pr, prog)
    cs, trace = circuit.traced(lay, air, publics, pf)[:2]
    wp, S = argument.small_params(lay)
    with tempfile.TemporaryDirectory() as tmp:
        proof = fast.prove_last(lay, trace, cs, wp, S, Path(tmp))[0]
    made, open_verify = Counter(), whir.open_verify

    def opening(H, tr, wp, pf, claim, weight):       # its own products are not the circuit's; the weight's are
        def counted(point):
            with products(made, "circuit"):
                return weight(point)
        for m in (circuit, argument, whir):
            m.e_mul = e_mul
        return open_verify(H, tr, wp, pf, claim, counted)
    whir.open_verify = opening
    try:
        with products(made, "circuit"):
            assert argument.verify(lay, cs, proof, wp, S)
    finally:
        whir.open_verify = open_verify
    # the small program leaves columns zero that a real one uses (a cell number's high digits), so the count is
    # made on the proof's own values
    work = verifier_work(lay, [proof["cells"], proof["next"]])
    work.pop("scale")
    return work, made["circuit"]


def report(lam: int, blowup: int) -> None:
    lay = layout(lam, blowup)
    pr, n, cols = lay.pr, lay.n, clog2(lay.ncols)
    work = verifier_work(lay)
    work.pop("scale")
    this, following = argument.slots(lay)
    values = len(this) + len(following)
    extras = dict(values=24 * values, zerocheck=24 * argument.D * n, constants=Consts.dummy(lay).size(lay))
    per_round = [f"{lay.blocks[i]}x{1 << lay.logL[i]}" for i in range(pr.rounds)]
    print(f"\nbig step at {lam} bits, blowup 2^{blowup}: ks {pr.ks}, queries {pr.queries}")
    print(f"  rows: {lay.nV:,} machine, {lay.nT:,} text, blocks {' '.join(per_round)}; {lay.used:,} of 2^{n} "
          f"({100 * lay.used / 2 ** n:.0f}%)")
    print(f"  columns: {lay.ncols} ({lay.B} index bits a row), {len(following)} values also read at the next row, {values} "
          f"values opened; cells 2^{n + cols} ({2 ** (n + cols) / 1e6:.1f}M)")
    print(f"  bytes beside the opening: {sum(extras.values()):,} {extras}")
    print(f"  verifier multiplications for the circuit: {sum(work.values()):,} {dict(work)}")


def multiproofs(lam: int, n: int = 20_000) -> list:
    """The digests in the last proof's multiproofs, all rounds together, for n random draws of its query indices."""
    wp, _ = measure.last_params(22, lam)
    rng, out = random.Random(0), []
    for _ in range(n):
        asked = []
        for i, q in enumerate(wp.queries):
            js = [(rng.randrange(2 ** wp.top(i)), None) for _ in range(q)]
            whir.multi_levels(js, wp.top(i), lambda lv, k: asked.append(k), lambda *_: None)
        out.append(len(asked))
    return out


if __name__ == "__main__":
    work, made = check_count()
    # an honest proof's first round polynomial is zero at 0 and 1, which makes one product of the real run trivial
    assert sum(work.values()) == made + 1, (work, made)
    print(f"counted this way on the small system: {sum(work.values()):,} products, as the verifier makes for a proof "
          f"outside the opening")
    for lam in (100, 128):
        for blowup in (2, 3):
            report(lam, blowup)
    for lam in (100, 128):
        c = multiproofs(lam)
        mean = sum(c) / len(c)
        sd = (sum((x - mean) ** 2 for x in c) / len(c)) ** 0.5
        print(f"\nlast proof at {lam} bits: multiproof digests over {len(c):,} draws of the indices: mean {mean:.1f}, "
              f"sd {sd:.1f}, fewest {min(c)}, most {max(c)}")
