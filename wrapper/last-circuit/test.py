"""Checks of the last circuit, on the big step's small system (bigstep.small_case).

    python3 -B test.py
"""
import copy
import random
import tempfile
import time
from dataclasses import replace
from pathlib import Path

import argument
import bigstep
import circuit
import fast
import whir
from circuit import Consts, Layout
from gl import P, ONE, ZERO, lift, e_add, e_sub, e_scale, e_mul, e_inv
from circuit import vm
from whir import Reject

t0 = time.time()
def e3(v): return tuple(v[:3])


# 0. the prover's library, if built, computes the permutation that gl.py defines
import gl
if gl.perm_cells.__defaults__[0]:
    draw = random.Random(0)
    for inp in [[0] * 8, [P - 1] * 8, [P + 5, 2 ** 64 + 1, -1] + [0] * 5] + [[draw.randrange(P) for _ in range(8)] for _ in range(200)]:
        assert gl.perm_cells(inp) == gl.perm_cells(inp, None), inp
    print("the library's permutation is gl.py's on 203 inputs, S-box outputs included")

KINDS = {"merkle": "output", "final polynomial": "final polynomial", **{name: "tie" for name in bigstep.ZEROS}}


def build(prog, publics, pf):
    """(layout, constants, trace, cells written, the big step's errors) for a proof of the right shape."""
    lay = Layout(pr, prog)
    cs, trace, used, errors = circuit.traced(lay, air, publics, pf, strict=False)
    assert cs.well_formed(lay)
    return lay, cs, trace, used, set(errors)


# 1. a valid proof satisfies every constraint on every row; 2. an invalid one breaks the constraints that stand
# for the checks the big step's verifier fails, and no others
case = bigstep.small_case()
air, pr, prog, vk, consts, committed, stage1, stage2, publics = case
pf = bigstep.prove(air, pr, prog, consts, committed, stage1, stage2, publics)
lay, cs, trace, used, errors = build(prog, publics, pf)
table = circuit.public(lay, cs).table()
assert not errors and lay.vk == tuple(vk) and circuit.check(lay, trace, table) is None
scalar, wide = circuit.constraints(lay, circuit.Row, trace[0], trace[1], {k: c[0] for k, c in table.items()})
bad, other = {}, []
for name, bpf, bpub, bvk, bprog in bigstep.invalid(case, pf):
    if tuple(bvk) != lay.vk:                           # other constants: another program, so another script
        other.append(name)
        continue
    blay, bcs, btrace, _, errors = build(bprog, bpub, bpf)
    failed = {c for _, c in circuit.failures(blay, btrace, circuit.public(blay, bcs).table())}
    assert errors and failed == {KINDS[e] for e in errors}, (name, errors, failed)
    bad[name] = (bcs, btrace)
print(f"{len(prog.rows)} machine rows, {pr.rounds} rounds: {len(scalar)} constraints in the base field and {len(wide)} in "
      f"the extension hold on all {lay.rows} rows; each of {len(bad)} invalid proofs breaks exactly those of the checks "
      f"the verifier fails")

# 3. the rows bind every public constant: changing any word of one breaks a constraint
words = cs.flat(lay)
for k in range(len(words)):
    changed = Consts.unflat(lay, words[:k] + [(words[k] + 1) % P] + words[k + 1:])
    assert circuit.check(lay, trace, circuit.public(lay, changed).table()), k
print(f"public constants: a change to any of their {len(words)} words breaks a constraint")

# and choosing them together does not help, because the machine absorbs their digest before it draws kappa. Without
# that, one equation at a known kappa bound them: other public values passed with the last coordinate of the
# opening's point and the weight moved to keep it. Those constants now break the digest's row; and a run on their
# digest has another kappa, where the equation fails
mc, out = bigstep.verify(air, pr, prog, vk, publics, pf, bind=circuit.binder(lay, pf))


def forged(d):
    c2 = copy.deepcopy(cs)
    c2.publics, c2.point[-1], c2.weight = [(publics[0] + 1) % P], e_add(cs.point[-1], d), ZERO
    for coef, z, start in out.terms:
        c2.weight = e_add(c2.weight, e_mul(coef, whir.eq_eval(whir.pow_point(z, pr.m - start), c2.point[start:])))
    return c2


f0, f1 = circuit.tie_value(lay, forged(ZERO)), circuit.tie_value(lay, forged(ONE))
c2 = forged(e_mul(e_sub(mc.get("tie"), f0), e_inv(e_sub(f1, f0))))          # the cell is affine in the shift
assert circuit.tie_value(lay, c2) == mc.get("tie")
ftrace = circuit.witness(lay, mc, pf, c2)[0]
assert {c for _, c in circuit.failures(lay, ftrace, circuit.public(lay, c2).table())} == {"input"}
mc2, _ = bigstep.verify(air, pr, prog, vk, publics, pf, bind=lambda *_: circuit.bind_value(lay, c2))
c2.kappa, c2.lam, c2.gam = (mc2.get(k) for k in ("kappa", "lam", "gam"))
ftrace = circuit.witness(lay, mc2, pf, c2)[0]
assert {c for _, c in circuit.failures(lay, ftrace, circuit.public(lay, c2).table())} == {"tie"}
print("public constants: chosen together to keep the one comparison, they break their digest's row or the comparison")

# 4. every cell the witness writes is constrained: after a change to it (the row's S-box cells recomputed, a bit
# flipped to the other bit) a constraint fails in its row or the one before
rng = random.Random(7)
sb = lay.at["sb"]
bits = set(range(lay.at["hb"], lay.at["hb"] + lay.B)) | {lay.at["b"]}
for row, col in sorted(used):
    old, cells = trace[row][col], trace[row][sb:sb + circuit.SBOXES]
    trace[row][col] = 1 - old if col in bits and old < 2 else (old + 1 + rng.randrange(P - 1)) % P
    if col < 8:
        trace[row][sb:sb + circuit.SBOXES] = circuit.perm_cells(trace[row][:8])[0]
    assert circuit.check(lay, trace, table, only=[(row - 1) % lay.rows, row]), (lay.where(row), col)
    trace[row][col], trace[row][sb:sb + circuit.SBOXES] = old, cells
for row, col in ((rng.randrange(lay.used), sb + rng.randrange(circuit.SBOXES)) for _ in range(200)):
    trace[row][col] ^= 1
    assert circuit.check(lay, trace, table, only=[row])
    trace[row][col] ^= 1
print(f"cells: a change to any of the {len(used)} cells the witness writes, or to an S-box cell, breaks a constraint")

# 5. an instruction word has one reading: its parts are digits with checked ranges. A row that reads another cell,
# or claims another multiplicity, breaks a constraint whatever the other parts are set to
at = lay.at
for row in [r for r in range(lay.nV) if prog.rows[r].op in circuit.vm.READS][:40]:
    for name, base in circuit.DIGITS + circuit.MULT:
        old = trace[row][at[name]]
        for v in set(range(base)) - {old}:
            trace[row][at[name]] = v
            assert circuit.check(lay, trace, table, only=[row]), (row, name, v)
        trace[row][at[name]] = old
# a constant's row has no multiplicity, reads nothing and names no cell, and a row that takes no input absorbs
# zero: cells that no instruction word gives, which could otherwise steer the lookups' sum or a challenge
for row in range(0, 2 * lay.nimm, 2):
    for name in ("m0", "m1", "rd") + tuple(name for name, _ in circuit.DIGITS):
        trace[row][at[name]] = 1
        assert ("constant" in {c for _, c in circuit.failures(lay, trace, table, only=[row])}), (row, name)
        trace[row][at[name]] = 0
for row in [r for r in range(lay.nV) if prog.rows[r].op in (vm.IMM, vm.KEEP, vm.SQUEEZE)][::7]:
    keep = trace[row][:]
    trace[row][1] = 5
    trace[row][sb:sb + circuit.SBOXES] = circuit.perm_cells(trace[row][:8])[0]
    assert "no input" in {c for _, c in circuit.failures(lay, trace, table, only=[row])}, row
    trace[row] = keep
# the register starts at zero: no row absorbs its first value, which a row that multiplies by it would turn into
# a result chosen after the lookups' challenges
trace[0][at["eq"]] = 5
assert "product start" in {c for _, c in circuit.failures(lay, trace, table, only=[0])}
trace[0][at["eq"]] = 0
# the row that draws gam is chosen when lam is known: it absorbs zero even if its word says that it reads a cell
row = prog.names["gam"]
keep = trace[row][:]
trace[row][1], trace[row][at["rd"]], trace[row][3] = 5, 1, trace[row][3] + 8
trace[row][sb:sb + circuit.SBOXES] = circuit.perm_cells(trace[row][:8])[0]
fails = {c for _, c in circuit.failures(lay, trace, table, only=[row])}
assert "input" in fails and "no input" not in fails and "word" not in fails, fails
trace[row] = keep
print("instruction words: no other digit of a cell's number or of a multiplicity satisfies a machine row; a constant's "
      "row has neither and names no cell, a row without input absorbs zero, and so does the last row whatever its "
      "word; the register starts at zero")

# the lookups: a machine row that claims a multiplicity one too high (the last row the checks use, so that every
# check still passes) leaves the lookups' sum nonzero at its end: with its own word in the text, where the cells'
# lookup is off by one fraction, and with the program's text, where the words' lookup is
k = prog.names["tie"]
other_prog = vm.Program(prog.rows[:k] + [replace(prog.rows[k], mult=1)] + prog.rows[k + 1:], prog.names, prog.exports)
olay, ocs, otrace, _, errors = build(other_prog, publics, pf)
assert not errors and {c for _, c in circuit.failures(olay, otrace, circuit.public(olay, ocs).table())} == {"sum's value"}
total, cap, text = e3(otrace[lay.nV][at["wsum"]:]), [0] * 4, prog.words()
for t in range(lay.nT):
    row = otrace[lay.nV + t]
    row[:8] = text[4 * t:4 * t + 4] + cap
    row[sb:sb + circuit.SBOXES], out = circuit.perm_cells(row[:8])
    row[at["wsum"]:at["wsum"] + 3], cap = total, out[4:]
    for j in range(4):
        total = e_add(total, e_inv(e_sub(e_sub(e_add(ocs.gam, e_mul(ocs.lam, ocs.lam)), lift(4 * t + j)),
                                         e_scale(text[4 * t + j], ocs.lam))))
otrace[lay.nV + lay.nT][at["wsum"]:at["wsum"] + 3] = total
assert {c for _, c in circuit.failures(lay, otrace, circuit.public(lay, ocs).table())} == {"sum's value"}
print("lookups: a run that differs from the program in one multiplicity leaves their sum nonzero, with either text")


# 6. the verifier can evaluate the public columns at a point from the constants alone; with more rows as well,
# where ranges of rows are no longer read off one table
def rand(k): return [tuple(rng.randrange(P) for _ in range(3)) for _ in range(k)]


for lay6 in (lay, Layout(pr, prog, 5000)):
    pub6 = circuit.public(lay6, cs)
    point = rand(lay6.n)
    values, count = pub6.at(point)
    eq = whir.eq_table(point)
    for name, col in pub6.table().items():
        brute = ZERO
        for v, w in zip(col, eq):
            if v not in (0, ZERO):
                brute = e_add(brute, e_mul(v, w) if isinstance(v, tuple) else e_scale(v, w))
        assert values[name] == brute, name
    print(f"public columns on {lay6.rows} rows: {len(values)} evaluated at a point from their terms, as the full sum "
          f"gives ({dict(count)})")
print(f"{time.time() - t0:.1f} s")

# 7. one commitment proves the trace: zerocheck, then one WHIR opening with SHA-256 trees
for _ in range(10):                                # the closed forms of the verifier's weight, against the sums
    a, b, (same, nxt, beta) = rand(4), rand(4), rand(3)
    ea, eb = whir.eq_table(a), whir.eq_table(b)
    brute, sums, bp = ZERO, [ZERO] * 17, ONE
    for x in range(16):
        brute = e_add(brute, e_mul(ea[x], e_add(e_mul(same, eb[x]), e_mul(nxt, eb[(x + 1) % 16]))))
        sums[x + 1], bp = e_add(sums[x], e_mul(bp, eb[x])), e_mul(bp, beta)
    assert argument.rows_weight(a, b, same, nxt) == brute
    assert argument.geometric(beta, b, tuple(range(18))) == (sums[16], sums + [sums[16]])
import zisk                                        # noqa: E402  the real layout has 128 columns, the small one more
zpr = zisk.params(100, 2)
for lay7 in (lay, Layout(zpr, bigstep.program(zisk.air(), zpr, (P - 2, P - 3, P - 4, P - 5)))):
    cols = circuit.clog2(lay7.ncols)
    theta, rho, pt = rand(1)[0], rand(lay7.n), rand(lay7.n + cols)
    this, following = argument.coefficients(lay7, theta)
    eqr, eqx, eqc = whir.eq_table(rho), whir.eq_table(pt[:lay7.n]), whir.eq_table(pt[lay7.n:])
    same = nxt = brute = ZERO                      # the weight at a point, from the columns' coefficients
    for y in range(lay7.rows):
        same, nxt = e_add(same, e_mul(eqr[y], eqx[y])), e_add(nxt, e_mul(eqr[y - 1], eqx[y]))
    for col in range(1 << cols):
        brute = e_add(brute, e_mul(eqc[col], e_add(e_mul(this[col], same), e_mul(following[col], nxt))))
    assert argument.weight_at(lay7, *argument.powers(lay7, theta), rho, pt) == brute, lay7.ncols

wp, S = argument.small_params(lay)
t1 = time.time()
proof = argument.prove(lay, trace, cs, wp, S)
t2 = time.time()
assert argument.verify(lay, cs, proof, wp, S)
sz = argument.size(lay, cs, proof, S)
with tempfile.TemporaryDirectory() as tmp:
    assert fast.prove_last(lay, trace, cs, wp, S, Path(tmp))[0] == proof
print(f"end to end: one tree, proved in {t2 - t1:.0f} s here and to the same proof by the Rust prover; "
      f"{sum(sz.values()):,} bytes {sz}")


def rejected(cs2, proof2):
    try:
        argument.verify(lay, cs2, proof2, wp, S)
    except Reject as e:
        return str(e)
    raise AssertionError("accepted")


why = {name: rejected(cs2, proof2) for name, cs2, proof2 in argument.invalid(lay, cs, proof)}
longer = copy.deepcopy(cs)
longer.gammas.append(ONE)
why["one constant too many"] = rejected(longer, proof)
with tempfile.TemporaryDirectory() as tmp:
    bcs, btrace = bad["a prover's wrong final"]
    why["the trace of an invalid proof"] = rejected(bcs, fast.prove_last(lay, btrace, bcs, wp, S, Path(tmp))[0])
bad_open = copy.deepcopy(proof)
bad_open["opening"].leaves[0][0][0] ^= 1
why["an opened leaf"] = rejected(cs, bad_open)
# next-row values that satisfy every constraint but are not the committed trace's: only the opening can tell.
# No constraint reads the unused rows at the end, so the row before one of them may claim any value for it.
w, free = lay.at["wsum"], lay.rows - 2
assert free > lay.used and trace[free][w] == 0
lie = [row[:] for row in trace]
lie[free][w] = 5
assert circuit.check(lay, lie, table) is None
why["a next-row value that is not the trace's"] = rejected(cs, argument.prove(lay, lie, cs, wp, S, shifted=trace))
# a changed value or constant no longer matches the sumcheck (the constants are absorbed before its challenges);
# the last two get past the constraint check and fail in the opening
assert list(why.values()) == ["constraints"] * 8 + ["shape", "constraints", "merkle", "final check"], why
print("  rejected: " + ", ".join(f"{k} ({v})" for k, v in why.items()))
print(f"{time.time() - t0:.1f} s")
