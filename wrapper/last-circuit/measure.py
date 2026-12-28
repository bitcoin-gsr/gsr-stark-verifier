"""Builds the verifier's script with `gsr build` and runs it on the pinned node.

    python3 -B measure.py            # the small system's proof; arbitrary values at its size; then ZisK's proof
                                     # through both steps at each real size

The real proofs need the Rust prover (cargo build --release --offline in ../prover), ZisK's proving key and patched
build (../big-step/zisk.py), and about 20 GB of memory.

Needs the verifier repository's build (tools/build.sh there): the node's bitcoin-util and the gsr CLI.
"""
from __future__ import annotations

import ast
import copy
import hashlib
import json
import os
import pickle
import random
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import argument
import bigstep
import circuit
import fast
import gl
import scriptgen
import whir
from circuit import Layout, Consts, clog2
from gl import P
from scriptgen import REPO, load

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "script-primitives"))
import last_stage  # noqa: E402

node = load("gsrnode", REPO / "tools/node.py")
GSR = REPO / "build/tools/bin/gsr"
BUILD = Path(__file__).resolve().parent / "build"
BUDGET = 10 ** 11


def build(lay: Layout, wp, H, real: bool, slot: tuple = None) -> tuple:
    """(script, summary of the build). Cached by the source's hash."""
    src = scriptgen.source(lay, wp, H, real, slot)[0]
    BUILD.mkdir(exist_ok=True)
    stem = BUILD / hashlib.sha256(src.encode()).hexdigest()[:16]
    if not stem.with_suffix(".hex").exists():
        stem.with_suffix(".gsr").write_text(src)
        run = subprocess.run([str(GSR), "build", str(stem.with_suffix(".gsr")), "-o", str(stem.with_suffix(".tmp"))],
                             capture_output=True, text=True)
        if run.returncode:
            raise RuntimeError(f"gsr build {stem}.gsr: {run.stderr[-3000:]}")
        stem.with_suffix(".json").write_text(run.stderr[run.stderr.index("{"):])
        stem.with_suffix(".tmp").rename(stem.with_suffix(".hex"))
    return bytes.fromhex(stem.with_suffix(".hex").read_text().strip()), json.loads(stem.with_suffix(".json").read_text())


def stack(summary: dict, items: dict) -> list:
    """The witness in the order the build names it."""
    out, msgs = [], list(items["msgs"])
    for name in summary["witness"]:
        out.append(msgs.pop() if name.startswith("msgs[") else items[name])     # the first round's item is on top
    assert not msgs
    return out


def run(script: bytes, wit: list) -> dict:
    return node.evalscript(script, wit, BUDGET)


def spend(script: bytes, wit: list, varops: int, funded: bool = True) -> dict:
    """The transaction that spends the leaf with this witness: its weight and the varops that weight funds.
    funded: the node runs the script inside it, on that budget."""
    tx = node.spend(script, wit)
    if funded:
        m = node.meter(tx)
        assert m["ok"] and m["varops"] == varops <= tx["varops_budget"], m.get("error")
    return dict(weight=tx["weight"], budget=tx["varops_budget"], varops=varops, script=len(script),
                witness=sum(map(len, wit)), items=len(wit))


def small_case() -> tuple:
    """The big step's small system: (layout, constants, trace, the last proof's parameters with multiproofs and
    grinding, its hash, the constants and trace of an invalid big-step proof)."""
    case = bigstep.small_case()
    air, pr, prog, vk, consts, committed, stage1, stage2, publics = case
    lay = Layout(pr, prog)

    def traced(cheat=""):
        pf = bigstep.prove(air, pr, prog, consts, committed, stage1, stage2, publics, cheat)
        return circuit.traced(lay, air, publics, pf, strict=False)[:2]
    return (lay, *traced(), *argument.small_params(lay), traced("fold"))


def failing(ref: dict) -> list:
    """The checks that fail, from scriptgen.reference's result."""
    return (["constraints"] * (ref["claim"] != ref["value"]) + ref["errors"]
            + ["final polynomial"] * any(d != gl.ZERO for d in ref["finals"])
            + ["final check"] * (ref["last"][0] != ref["last"][1]))


def small() -> None:
    """The verifier itself on the small system's proof, and on that proof with one part changed."""
    lay, cs, trace, wp, S, (bad_cs, bad_trace) = small_case()
    with tempfile.TemporaryDirectory() as tmp:
        proof = fast.prove_last(lay, trace, cs, wp, S, Path(tmp))[0]
        invalid = fast.prove_last(lay, bad_trace, bad_cs, wp, S, Path(tmp))[0]
    assert argument.verify(lay, cs, proof, wp, S)
    script, summary = build(lay, wp, S, True)
    wit = stack(summary, scriptgen.witness(lay, cs, proof, wp))
    r = run(script, wit)
    assert r["ok"], r["error"]
    tx = spend(script, wit, r["varops"], False)          # so small a proof does not fund its varops
    print(f"small system (2^{lay.n} rows, {lay.ncols} columns, opening {wp.ks} with {wp.queries} queries): script "
          f"{len(script):,} B ({summary['plain_bytes']:,} before compression), witness {tx['witness']:,} B, "
          f"{tx['varops']:,} varops: accepted")

    cases = {name: (cs2, bad) for name, cs2, bad in argument.invalid(lay, cs, proof)}
    cases["the trace of an invalid big-step proof"] = (bad_cs, invalid)
    for name, change in whir.mutations(wp).items():
        cases[f"the opening's {name}"] = (cs, {**proof, "opening": whir.mutated(proof["opening"], change)})
    for cheat, check in whir.ALONE.items():              # proofs that fail one check of the opening and no other
        bad = argument.prove(lay, trace, cs, wp, S, cheat=cheat)
        assert failing(scriptgen.reference(lay, cs, bad, wp, S)) == [check], cheat
        cases[f"a prover's {cheat}, failing only the {check}"] = (cs, bad)
    why = {}
    for name, (cs2, bad) in cases.items():
        try:
            argument.verify(lay, cs2, bad, wp, S)
        except whir.Reject:
            pass
        else:
            raise AssertionError(name)
        res = run(script, stack(summary, scriptgen.witness(lay, cs2, bad, wp)))
        assert not res["ok"], name
        why[name] = res["error"].replace("Script failed an ", "").replace(" operation", "").replace(
            "Script evaluated without error but finished with a false/empty top stack element", "false")
    print(f"  {len(why)} changed proofs rejected: " + ", ".join(f"{k} ({v})" for k, v in why.items()))


# ------------------------------------------------------------------ arbitrary values
class Periodic:
    """A Merkle tree whose leaves repeat with a short period, so that it opens at any index and commits to no
    polynomial. With 2^depth leaves it is an ordinary tree."""

    def __init__(self, H, depth: int, leaves: list):
        self.leaves, self.layers = leaves, [[H.leaf(leaf) for leaf in leaves]]
        for _ in range(depth):
            below = self.layers[-1]
            self.layers.append([H.node(below[2 * x % len(below)], below[(2 * x + 1) % len(below)])
                                for x in range(max(len(below) // 2, 1))])

    def node(self, level: int, x: int): return self.layers[level][x % len(self.layers[level])]
    def leaf(self, j: int): return self.leaves[j % len(self.leaves)]
    def root(self): return self.node(len(self.layers) - 1, 0)
    def path(self, j: int): return [self.node(lv, (j >> lv) ^ 1) for lv in range(len(self.layers) - 1)]


WORK = {}                # ground nonces by (state, bits, kind): proofs that start alike share them


def arbitrary_proof(lay: Layout, cs: Consts, wp, H, full: bool = False, edit: tuple = None, swap: dict = None,
                    nonce: tuple = None) -> dict:
    """A proof in shape only: its transcript, its proofs of work and its Merkle paths are real, its field values
    arbitrary. full: ordinary trees, instead of one leaf repeated. edit: (part, word) sets one word to p. swap: as
    scriptgen.reference takes it. nonce: (which, "short" or "long"): that nonce misses by one bit, or has one
    byte more; which is ("q", round) or ("f", round, message). Also returns the trees and the indices."""
    rng, R, D = random.Random(7), wp.rounds, argument.D

    def draw(part, count):
        ws = [rng.randrange(P) for _ in range(count)]
        if edit and edit[0] == part:
            ws[edit[1]] = P
        return ws
    def ext(part, k):
        ws = draw(part, 3 * k)
        return [tuple(ws[3 * t:3 * t + 3]) for t in range(k)]
    def work(which, bits):
        kind = nonce[1] if nonce and nonce[0] == which else ""
        key, n = (tr.state, bits, kind), 0
        while key not in WORK:
            cand = n.to_bytes(whir.NONCE, "little") + b"\0" * (kind == "long")
            if int.from_bytes(hashlib.sha256(tr.state + cand).digest()[:8], "little") >> (64 - bits) == (kind == "short"):
                WORK[key] = cand
            n += 1
        tr.absorb_digest(WORK[key])
        return WORK[key]

    this, following = argument.slots(lay)
    made = []
    for i in range(R):
        made.append(Periodic(H, wp.depth(i), [draw(f"leaf{i}", (1 if i == 0 else 3) << wp.ks[i])
                                              for _ in range(1 << wp.depth(i) if full else 1)]))
    op = whir.Proof(roots=[t.root() for t in made])
    tr = argument.start(scriptgen.suite(swap), lay, cs, op.roots[0])
    for _ in range(lay.n + 1):
        tr.ext()
    msgs, indices = [], []
    for i in range(lay.n):
        msgs.append(ext(f"msg{i}", D))
        tr.absorb(whir.flat(msgs[-1]))
        tr.ext()
    cells, nxt = ext("cells", len(this)), ext("next", len(following))
    tr.absorb(whir.flat(cells) + whir.flat(nxt))
    tr.ext()
    for i in range(R):
        op.sumcheck.append([])
        op.fold_nonces.append([])
        for t, msg in enumerate(zip(*[iter(ext(f"sc{i}", 2 * wp.ks[i]))] * 2)):
            op.sumcheck[-1].append(msg)
            tr.absorb(msg[0] + msg[1])
            if wp.fold_pow:
                op.fold_nonces[-1].append(work(("f", i, t), wp.fold_pow))
            tr.ext()
        if i == R - 1:
            op.final_coeffs = ext("fin", 1 << wp.m_final)
            tr.absorb(whir.flat(op.final_coeffs))
        else:
            tr.absorb_digest(op.roots[i + 1])
            tr.ext()
            op.ood.append(ext(f"ood{i}", 1))
            tr.absorb(whir.flat(op.ood[-1]))
        if wp.query_pow:
            op.nonces.append(work(("q", i), wp.qpow(i)))
        indices.append([tr.index(q, wp.depth(i)) for q in range(wp.queries[i])])
        op.leaves.append([made[i].leaf(j) for j in indices[-1]])
        op.paths.append(whir.round_paths(wp, i, indices[-1], [made[i].path(j) for j in indices[-1]]))
        if i < R - 1:
            tr.ext()
    op.final_sumcheck = list(zip(*[iter(ext("fsc", 2 * wp.m_final))] * 2))
    return dict(sumcheck=msgs, cells=cells, next=nxt, opening=op, trees=made, indices=indices)


def arbitrary(lay: Layout, wp, H) -> None:
    """The script that compares three checks with given values (source(real=False)), on arbitrary values: every
    result is that of the Python verifier. Each refused case is a proof made again around one change, so that only
    the check of that change can refuse: every word set to p, every input a byte longer, every nonce a bit short,
    and queries reopened at an index one bit away."""
    cs = Consts.dummy(lay)
    script, summary = build(lay, wp, H, False)
    R, n, D = wp.rounds, lay.n, argument.D

    def given(proof, cs2=cs, swap=None, fails=()):
        exp = scriptgen.reference(lay, cs2, proof, wp, H, swap)
        assert exp["errors"] == list(fails), exp["errors"]           # every other proof of work and Merkle path holds
        return scriptgen.witness(lay, cs2, proof, wp, exp)
    def case(cs2=cs, raw=None, fails=(), **how):
        return {**given(arbitrary_proof(lay, cs2, wp, H, **how), cs2, how.get("swap"), fails), **(raw or {})}
    def refused(items): return not run(script, stack(summary, items))["ok"]

    proof = arbitrary_proof(lay, cs, wp, H, True)
    items = given(proof)
    wit = stack(summary, items)
    r = run(script, wit)
    assert r["ok"], r["error"]
    changes = {name: scriptgen.num(int.from_bytes(items[name], "little") + 1)
               for name in ("expvalue", "expclaim", "explhs", "explast")}
    changes["expfd"] = bytes([items["expfd"][0] ^ 1]) + items["expfd"][1:]
    for name in list(items):                                         # each input, one bit changed
        if name[:2] in ("to", "pa", "pm", "lv", "qn", "sc", "fi", "fs", "oo"):
            changes[name] = bytes([items[name][0] ^ 1]) + items[name][1:]
    for name, value in changes.items():
        assert refused({**items, name: value}), name
    # a nonce one bit short, and one a byte longer that is ground to be valid
    nonces = [("f", i, t) for i in range(R) for t in range(wp.ks[i])] + [("q", i) for i in range(R)]
    for which in nonces:
        assert refused(case(full=True, nonce=(which, "short"), fails=["proof of work"])), which
        if which[0] == "q":
            assert refused(case(full=True, nonce=(which, "long"))), which
    # a query reopened at another index: the leaf and the path of that place, so only the index is wrong
    reopened = 0
    for i in range(R):
        depth = wp.depth(i)
        for q in (0, wp.queries[i] - 1):
            for bit in range(depth):
                j = proof["indices"][i][q] ^ 1 << bit
                op, tree = copy.deepcopy(proof["opening"]), proof["trees"][i]
                js = [j if t == q else x for t, x in enumerate(proof["indices"][i])]
                op.leaves[i][q], op.paths[i] = tree.leaf(j), whir.round_paths(wp, i, js, [tree.path(x) for x in js])
                assert refused(given({**proof, "opening": op}, fails=["merkle"])), (i, q, bit)
                reopened += 1
    count = 0
    this, following = argument.slots(lay)
    parts = ([(f"msg{i}", 3 * D) for i in range(n)] + [("cells", 3 * len(this)), ("next", 3 * len(following))]
             + [(f"sc{i}", 6 * wp.ks[i]) for i in range(R)] + [(f"ood{i}", 3) for i in range(R - 1)]
             + [("fin", 3 << wp.m_final), ("fsc", 6 * wp.m_final)]
             + [(f"leaf{i}", (1 if i == 0 else 3) << wp.ks[i]) for i in range(R)])
    for part, words in parts:
        for word in range(words):
            count += 1
            assert refused(case(edit=(part, word))), (part, word)
    flat = cs.flat(lay)
    for i in range(len(flat)):
        count += 1
        assert refused(case(Consts.unflat(lay, flat[:i] + [P] + flat[i + 1:]))), i
    # an input a byte longer: those the script reads in pieces, then those the transcript absorbs whole
    one = case()
    for name in [f"{kind}{i}" for kind in ("lv", "pa", "pm", "sc") for i in range(R) if f"{kind}{i}" in one] + ["fsc"]:
        assert refused({**one, name: one[name] + b"\0"}), name
    for name in ["consts", "vals", "top0", "fin"] + [f"top{i}" for i in range(1, R)] + [f"ood{i}" for i in range(R - 1)]:
        longer = one[name] + b"\0"
        assert refused(case(swap={one[name]: longer}, raw={name: longer})), name
    longer = one["msgs"][0] + b"\0"
    bad = case(swap={one["msgs"][0]: longer})
    assert refused({**bad, "msgs": [longer] + bad["msgs"][1:]})
    print(f"small system, arbitrary values: script {len(script):,} B, witness {sum(map(len, wit)):,} B, {r['varops']:,} "
          f"varops; {len(changes)} changed inputs, {len(nonces)} nonces a bit short, {reopened} queries reopened at "
          f"another index, {count} words equal to p and longer inputs refused")


REAL = [(100, 2), (100, 3), (128, 2), (128, 3)]      # security, and the big step's blowup
CIRCUIT = hashlib.sha256(Path(circuit.__file__).read_bytes()).hexdigest()      # a last proof is of this circuit


def cached(name: str, key, make):
    """make()'s result, kept in build/ under the key and the permutation's constants."""
    path = BUILD / f"{name}-{hashlib.sha256(repr((key, gl.RC_PART, gl.DIAG)).encode()).hexdigest()[:16]}.pkl"
    if not path.exists():
        BUILD.mkdir(exist_ok=True)
        path.write_bytes(pickle.dumps(make()))
    return pickle.loads(path.read_bytes())


def big_step(args, final: Path = None) -> tuple:
    """ZisK's last stage proved again by the big step (zisk.prove): (air, parameters, program, constants'
    commitment, public values, proof, seconds by step). It uses every core. final: a ZisK proof before its last
    stage, in place of the fixture's."""
    import zisk
    program = bigstep.program(zisk.air(), zisk.params(*args), (0, 0, 0, 0)).digest()     # but for the commitment
    of = (hashlib.sha256(final.read_bytes()).hexdigest(),) if final else ()
    return cached("bigstep", (args, zisk.params(*args), program, *of), lambda: zisk.prove(*args, *([final] if final else [])))


def last_params(h: int, lam: int, blowup: int = None) -> tuple:
    """The last proof's WHIR parameters and hash: last_stage.LAST, or at another blowup the fewest queries that
    security.py's search finds there with the same grinding; each round's paths as one multiproof."""
    H = whir.Sha(last_stage.DIGEST[lam])
    b, ks, queries, fold, query = last_stage.LAST[lam]
    assert h == 22                                      # what the table is for
    if blowup not in (None, b):
        b, cmd = blowup, [sys.executable, "-I", "-B", str(Path(__file__).resolve().parents[1] / "security.py"), "search", str(lam), str(blowup), str(fold), ",".join(map(str, query))]
        ks, queries, _ = ast.literal_eval(subprocess.run(cmd + ["default"] * (lam != 100), capture_output=True, text=True, check=True).stdout)
    return whir.Params(h, b, ks, queries, fold_pow=fold, query_pow=query, multi=True), H


def last_step(args, blowup: int = None, final: Path = None) -> tuple:
    """The last circuit for that proof, proved by the Rust prover at that blowup: (layout, parameters, hash,
    constants, proof, seconds by step)."""
    air, pr, prog, vk, publics, pf, _ = big_step(args, final)
    lay = Layout(pr, prog)
    wp, H = last_params(lay.n + clog2(lay.ncols), args[0], blowup)

    def make():
        t0 = time.time()
        cs, trace = circuit.traced(lay, air, publics, pf)[:2]
        t1 = time.time()
        with tempfile.TemporaryDirectory() as tmp:
            proof, times = fast.prove_last(lay, trace, cs, wp, H, Path(tmp))
        return cs, proof, dict(witness=round(t1 - t0, 1), **{k: times[k] for k in ("commit", "zerocheck", "open", "all")})
    return (lay, wp, H, *cached("last", (args, pr, wp, H.digest_bytes, whir.NONCE, prog.digest(), CIRCUIT, *([pf.roots] if final else [])), make))


def proved(args, blowup: int = None) -> dict:
    """ZisK's proof through both steps and the verifier's own script, run by the node inside the transaction that
    spends it, on the varops that transaction funds."""
    big = big_step(args)[-1]
    lay, wp, H, cs, proof, last = last_step(args, blowup)
    assert argument.verify(lay, cs, proof, wp, H)
    script, summary = build(lay, wp, H, True)
    wit = stack(summary, scriptgen.witness(lay, cs, proof, wp))
    r = run(script, wit)
    assert r["ok"], r["error"]
    own = sum(big[k] for k in ("commit stage 1", "commit stage 2", "zerocheck", "batching", "open"))
    out = dict(label=f"{args[0]} bits, blowup 2^{args[1]} then 2^{wp.log_blowup}", rows=lay.used, big=big, big_own=round(own, 1),
               last=last, **spend(script, wit, r["varops"]))
    bad = {name: (cs2, changed) for name, cs2, changed in argument.invalid(lay, cs, proof)}
    for name, change in whir.mutations(wp).items():
        bad[f"the opening's {name}"] = (cs, {**proof, "opening": whir.mutated(proof["opening"], change)})
    for name, (cs2, changed) in bad.items():
        assert not run(script, stack(summary, scriptgen.witness(lay, cs2, changed, wp)))["ok"], name
    print(f"{out['label']}, ZisK's proof: script {out['script']:,} B, witness {out['witness']:,} B in {out['items']} items, "
          f"spend {out['weight']:,} WU, {out['varops']:,} varops of {out['budget']:,} funded: accepted by the node in "
          f"its transaction; {len(bad)} changed proofs rejected. Proving: the big step {own:.0f} s (its two commitments, "
          f"zerocheck, batching and opening), the last circuit's trace {last['witness']:.0f} s in Python and its proof "
          f"{last['all']:.0f} s")
    return out


def prebuild(args) -> None:
    sys.setrecursionlimit(100_000)
    if len(args) == 3:
        build(*last_step(args[:2], args[2])[:3], True)
    else:
        lay, _, _, wp, S, _ = small_case()
        build(lay, wp, S, *args)


if __name__ == "__main__":
    from multiprocessing import Pool
    sys.setrecursionlimit(100_000)
    t0 = time.time()
    jobs = int(os.environ.get("JOBS", 1))           # builds at a time; each may use several cores
    lower = [(*case, int(b)) for b in sys.argv[1:] for case in REAL[::2]]      # measure.py 8 10: the last proof at
    for *case, blowup in lower:                                                # blowup 2^8 and 2^10, for the prover
        last_step(tuple(case), blowup)
    with Pool(jobs) as pool:
        pool.map(prebuild, lower)
    if lower:
        sys.exit([proved(tuple(case), blowup) for *case, blowup in lower] and None)
    for case in REAL:                                # one at a time: each takes every core
        last_step(case)
    with Pool(jobs) as pool:                         # the builds, a few minutes each unless cached
        pool.map(prebuild, [(True,), (False,)] + [(*case, None) for case in REAL])
    small()
    lay, _, _, wp, S, _ = small_case()
    arbitrary(lay, wp, S)
    out = [proved(case) for case in REAL]
    (BUILD / "results.json").write_text(json.dumps({f"{lam}/{blowup}": r for (lam, blowup), r in zip(REAL, out)}, indent=1))
    print(f"{time.time() - t0:.0f} s")
