#!/usr/bin/env python3
"""A settlement of the account rollup (gsr-rollup) on gsr-bridge/v1, on regtest, with the ZisK two-step verifier in
the settle leaves. The steps of gsr-rollup's rollup/zkproof/regtest_one_batch.py, with ZisK in place of RISC Zero:

  python3 -B settle.py key        the program's key: ZisK's setup of the guest (needs ZisK's full proving key)
  python3 -B settle.py prepare    regtest, the settle leaves with the verifier for this guest (last-circuit/slot.py's
                                  form), genesis, two deposits, and batch 1: both deposits, alice -> carol 50k, bob
                                  withdraws 30k. The guest runs in ZisK's emulator and its output must be pi.
  python3 -B settle.py prove      ZisK's proof of the batch, then the wrapper's two steps
  python3 -B settle.py finish     a settlement of another transition with this proof is refused; S1 is mined under
                                  standard policy; the tree rebuilt from chain data has S1's root
  python3 -B settle.py tamper     off chain, on the bridge's consensus runner: S1 as `finish` builds it is valid, and
                                  with one byte changed in any one proof item it is not

State is kept in build/. Node ports 28843/28844. Build the guest first: cargo-zisk build --release.
"""
import dataclasses
import hashlib
import json
import os
import pickle
import re
import struct
import subprocess
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
VERIFIER = HERE.parents[1]
ROLLUP = VERIFIER.parent / "gsr-rollup/rollup"          # a checkout of gsr-rollup beside this repository
sys.path[:0] = [str(HERE.parent / "last-circuit"), str(ROLLUP), str(ROLLUP / "tests")]
import paths  # noqa: E402,F401  (puts the bridge on sys.path)
import covenants  # noqa: E402
import ledger  # noqa: E402
import live_runs  # noqa: E402
import transactions  # noqa: E402
from gsrlib import Regtest, sha, sign_schnorr  # noqa: E402
import measure  # noqa: E402
import scriptgen  # noqa: E402

BUILD = HERE / "build"
ELF = HERE / "target/elf/riscv64ima-zisk-zkvm-elf/release/bridge-guest-zisk"
KEY = VERIFIER / "build/zisk-key/unpacked/provingKey"
ZISK = VERIFIER / "build/zisk-build/zisk/target/release/cargo-zisk"
CASE = measure.REAL[0]                         # 100 bits
ENV = dict(os.environ, PATH=os.environ["PATH"] + ":" + str(Path.home() / ".zisk/bin"),
           RUSTUP_TOOLCHAIN="1.97-aarch64-apple-darwin", PROOFMAN_SETTLE_TIMEOUT_S="14400")


def node():
    return Regtest(BUILD / "regtest", rpcport=28843, port=28844)


def key():
    """The program's key: the root ZisK's setup computes for the guest's ROM, the first four public values of
    every proof of it. `prove` checks that the proof's are these."""
    t0 = time.time()
    out = subprocess.run([str(ZISK), "setup", "-e", str(ELF), "-k", str(KEY)], capture_output=True, text=True, env=ENV)
    (BUILD / "setup.log").write_text(out.stdout + out.stderr)
    name = re.search(r"Hash ID: ([0-9a-f]{64})", out.stdout + out.stderr)
    kept = list((Path.home() / ".zisk/cache").glob(f"{name.group(1)}_*.verkey.bin")) if name else []
    assert out.returncode == 0 and len(kept) == 1, "setup failed: see build/setup.log"
    vk = list(struct.unpack("<4Q", kept[0].read_bytes()))          # where ZisK keeps the root it computed
    (BUILD / "key.json").write_text(json.dumps({"elf": hashlib.sha256(ELF.read_bytes()).hexdigest(), "key": vk}))
    print(f"program key {vk} ({time.time() - t0:.0f} s)")


def verifier():
    """(vscript, the build's summary) for this guest: the slot form for a 32-byte output."""
    k = json.loads((BUILD / "key.json").read_text())
    assert k["elf"] == hashlib.sha256(ELF.read_bytes()).hexdigest(), "the guest was rebuilt since `key`"
    lay, wp, H = measure.last_step(CASE)[:3]             # the layout is every program's
    return measure.build(lay, wp, H, True, (k["key"], 32)), k["key"]


def emulate(raw: bytes, pi: bytes) -> int:
    """The guest in ZisK's emulator on a batch: its public output must be pi and nothing else. Returns its steps."""
    (BUILD / "s1.zin").write_bytes(struct.pack("<Q", len(raw)) + raw + bytes(-len(raw) % 8))
    out = subprocess.run(["ziskemu", "-e", str(ELF), "-i", str(BUILD / "s1.zin"), "-o", str(BUILD / "s1.out"), "-m"],
                         capture_output=True, text=True, env=ENV, check=True)
    got = (BUILD / "s1.out").read_bytes()
    assert got[:32] == pi and not any(got[32:]), "the guest's output is not pi"
    return int(re.search(r"steps=(\d+)", out.stdout + out.stderr).group(1))


def prepare():
    (vscript, _), vk = verifier()
    covenants.use_side_system(ledger.REQ_LEN, vscript)
    rt = node()
    rt.start()
    net = live_runs.Network(rt, rt.wallet, rt.mine)
    try:
        ws = live_runs.build_people(net)
        for w in ws.values():
            net.fund_wallet(w, 6, 1_000_000)
        net.mine(1)
        A, Bk, C, OPB = (live_runs.l2(n) for n in ("alice", "bob", "carol", "operator-beneficiary"))
        bridge = transactions.Bridge(T_op=3, K=4, operator_label="operator R")
        tree0 = ledger.AccountTree(8)
        tree0.set(0, live_runs.l2("creator")[1], 10_000, 0)
        g, gs = bridge.genesis(ws["creator"], tree0.root()[0], tree0.total(), ledger.leaves_blob(tree0),
                               height=net.height(), side=tree0)
        bridge.head.born = net.send("genesis (settle leaves with the ZisK verifier)", g, gs)["height"]
        ws["creator"].coins.append(transactions.utxo_of(g, 2))
        d1, d1s, dep1 = bridge.deposit_tx(ws["alice"], A[1], 200_000, R=6)
        net.send("deposit alice 200k", d1, d1s, mine=False)
        d2, d2s, dep2 = bridge.deposit_tx(ws["bob"], Bk[1], 150_000, R=6)
        net.send("deposit bob 150k", d2, d2s)
        for w, t in ((ws["alice"], d1), (ws["bob"], d2)):
            w.coins.append(transactions.utxo_of(t, 1))
        du1, du2 = transactions.utxo_of(d1, 0), transactions.utxo_of(d2, 0)
        batch = ledger.Batch(deposits=[(du1.outpoint36, du1.value, dep1), (du2.outpoint36, du2.value, dep2)], beneficiary=OPB[1])
        tmp = bridge.head.side.copy()
        for _, amt, dep in batch.deposits:
            ledger.credit(tmp, dep[32:64], amt)
        ia, ib = tmp.by_pk[A[1]], tmp.by_pk[Bk[1]]
        batch.transfers.append((ia, C[1], 50_000, 0, sign_schnorr(A[0], ledger.transfer_msg(bridge.bid, ia, C[1], 50_000, 0), aux=bytes(32))))
        bob_dest = bytes(ws["bob"].spk)
        batch.withdrawals.append((ib, 30_000, bob_dest, 0,
                                  sign_schnorr(Bk[0], ledger.withdraw_msg(bridge.bid, ib, 30_000, bob_dest, 0), aux=bytes(32))))
        args = (bridge.bid, bridge.head.side, bridge.head.utxo.value, bridge.head.seq, batch)
        t1, tr1 = ledger.run_program(*args)
        pi = transactions.pi_of(bridge.bid, tr1.th())
        steps = emulate(ledger.encode(*args), pi)
        (BUILD / "final.bin").unlink(missing_ok=True)          # a proof of an earlier batch
        (BUILD / "state.pkl").write_bytes(pickle.dumps({"bridge": bridge, "ws": ws, "t1": t1, "tr1": tr1, "du": (du1, du2),
                                                        "key": vk, "log": live_runs.LOG}))
        print(json.dumps({"bridge_id": bridge.bid.hex(), "pi": pi.hex(), "guest_steps": steps, "verifier_bytes": len(vscript)}))
    finally:
        rt.stop()


def resume():
    st = pickle.loads((BUILD / "state.pkl").read_bytes())
    live_runs.LOG[:] = st["log"]
    (vscript, summary), vk = verifier()
    assert vk == st["key"]
    covenants.use_side_system(ledger.REQ_LEN, vscript)
    i = st["bridge"].inst
    assert covenants.Instance(i.gen, i.operator_pk, i.T_op, i.K).head_root == i.head_root
    return st, summary


def prove():
    """ZisK's proof of the batch up to its last stage, then the wrapper's two steps in place of that stage."""
    st, summary = resume()
    pi = transactions.pi_of(st["bridge"].bid, st["tr1"].th())
    final, times = BUILD / "final.bin", {}
    if not final.exists():
        t0 = time.time()
        out = subprocess.run([str(ZISK), "prove", "-e", str(ELF), "-i", str(BUILD / "s1.zin"), "-k", str(KEY), "-o", str(final)],
                             capture_output=True, text=True, env=ENV)
        (BUILD / "prove.log").write_text(out.stdout + out.stderr)
        assert out.returncode == 0 and final.exists(), "ZisK's prove failed: see build/prove.log"
        times["zisk"] = round(time.time() - t0, 1)
    t0 = time.time()
    lay, wp, H, cs, proof, last = measure.last_step(CASE, final=final)
    times["two steps"] = round(time.time() - t0, 1)
    out = b"".join(w.to_bytes(4, "little") for w in cs.publics[4:12])
    assert cs.publics[:4] == st["key"] and out == pi and not any(cs.publics[12:]), "the proof is not of this batch"
    items = measure.stack(summary, {**scriptgen.witness(lay, cs, proof, wp, slot=(st["key"], 32)), "jd": b""})[:-1]
    (BUILD / "items.pkl").write_bytes(pickle.dumps(items))
    (BUILD / "proving.json").write_text(json.dumps({**times, "last": last}))
    print(json.dumps({"pi": pi.hex(), "proof_items": len(items), "proof_bytes": sum(map(len, items)), **times}))


def finish():
    st, _ = resume()
    bridge, ws, tr1, t1 = st["bridge"], st["ws"], st["tr1"], st["t1"]
    items = pickle.loads((BUILD / "items.pkl").read_bytes())
    rt = node()
    rt.start(fresh=False)
    net = live_runs.Network(rt, rt.wallet, rt.mine)
    try:
        du1, du2 = st["du"]
        # binding: a settlement of another transition (only the beneficiary differs) with this proof is refused
        other = dataclasses.replace(tr1, beneficiary=sha(b"another beneficiary"))
        Sx, Sxs, _ = bridge.settle_tx(other, [du1, du2], [], ws["sponsor"], height=net.height(), proof=items)
        neg = net.send("NEG S1 with the proof of another transition", Sx, Sxs, expect_ok=False, give_back=ws["sponsor"])
        S1, S1s, adv1 = bridge.settle_tx(tr1, [du1, du2], [], ws["sponsor"], height=net.height(), mode="op", side=t1,
                                         proof=items)
        r = net.send("S1 settlement with the ZisK proof (operator; 2 deposits, 1 transfer, 1 withdrawal paying bob 30k)",
                     S1, S1s, da_bytes=len(tr1.da))
        bridge.advance(S1, *adv1)
        assert ledger.replay_da(8, [bridge.genesis_da, tr1.da]).root() == t1.root(), "DA replay mismatch"
        out = {"pi": transactions.pi_of(bridge.bid, tr1.th()).hex(), "S1": r, "refused": neg,
               "proving": json.loads((BUILD / "proving.json").read_text()), "da_replay_root_matches": True}
        (BUILD / "settlement.json").write_text(json.dumps(out, indent=1, default=str) + "\n")
        print(json.dumps({k: r.get(k) for k in ("txid", "weight", "varops", "varops_budget", "accepted", "height")}))
        print("refused:", neg.get("reject"), neg.get("consensus_error"))
    finally:
        rt.stop()


def tamper():
    from gsrlib import measure_tx
    st, _ = resume()
    items = pickle.loads((BUILD / "items.pkl").read_bytes())
    coins = list(st["ws"]["sponsor"].coins)
    def run(proof):
        st["ws"]["sponsor"].coins[:] = coins
        S, spent, _ = st["bridge"].settle_tx(st["tr1"], list(st["du"]), [], st["ws"]["sponsor"], mode="op", side=st["t1"],
                                             height=st["bridge"].head.born + 2, proof=proof)
        return measure_tx(S, spent)
    good = run(items)
    assert not good.get("error"), good
    for k, item in enumerate(items):
        if item:
            j = len(item) // 2
            assert run(items[:k] + [item[:j] + bytes([item[j] ^ 1]) + item[j + 1:]] + items[k + 1:]).get("error"), k
    print(f"valid: {good['varops']:,} of {good['budget']:,} varops; refused with a byte changed in each of "
          f"{sum(1 for i in items if i)} items")


if __name__ == "__main__":
    sys.setrecursionlimit(100_000)
    BUILD.mkdir(exist_ok=True)
    {"key": key, "prepare": prepare, "prove": prove, "finish": finish, "tamper": tamper}[sys.argv[1]]()
