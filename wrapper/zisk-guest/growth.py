#!/usr/bin/env python3
"""How a settlement grows with the transfers in its batch: weight, varops, and the guest's steps in ZisK's emulator.
The bridge's own settle code with its stand-in verifier, which is right for the growth: a verifier's part is constant.

  python3 -B growth.py

Three kinds of batch: transfers between accounts that are all different, to accounts that do not exist yet, and
between one pair again and again. Build the guest first: cargo-zisk build --release.
"""
import os
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROLLUP = HERE.parents[2] / "gsr-rollup/rollup"              # a checkout of gsr-rollup beside this repository
sys.path[:0] = [str(ROLLUP), str(ROLLUP / "tests")]
import paths  # noqa: E402,F401  (puts the bridge on sys.path)
import covenants  # noqa: E402
import ledger  # noqa: E402
import transactions  # noqa: E402
from gsrlib import measure_tx, sha, sign_schnorr  # noqa: E402

ELF = HERE / "target/elf/riscv64ima-zisk-zkvm-elf/release/bridge-guest-zisk"
ENV = dict(os.environ, PATH=os.environ["PATH"] + ":" + str(Path.home() / ".zisk/bin"))
ACCOUNTS = 120
KEYS = [covenants.key(f"l2 user {i}") for i in range(ACCOUNTS)]


def steps(raw: bytes) -> int:
    """The guest's steps on a batch, in ZisK's emulator."""
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "batch.zin"
        f.write_bytes(struct.pack("<Q", len(raw)) + raw + bytes(-len(raw) % 8))
        out = subprocess.run(["ziskemu", "-e", str(ELF), "-i", str(f), "-m"], capture_output=True, text=True, env=ENV,
                             check=True)
    return int(re.search(r"steps=(\d+)", out.stdout + out.stderr).group(1))


def settle(n: int, kind: str) -> tuple:
    """(weight, varops, DA bytes, guest steps) of a settlement of n transfers of that kind."""
    w = transactions.Wallet("growth")
    for k in range(3):
        w.coins.append(transactions.Utxo(sha(b"growth %d" % k).hex(), 0, 50_000_000, bytes(w.spk)))
    b = transactions.Bridge(3, 4)
    t0 = ledger.AccountTree(8)
    for i in range(ACCOUNTS):
        t0.set(i, KEYS[i][1], 100_000, 0)
    b.genesis(w, t0.root()[0], t0.total(), ledger.leaves_blob(t0), height=100, side=t0)
    batch = ledger.Batch(beneficiary=covenants.key("growth op")[1])
    for k in range(n):
        frm, to, nonce = {"different": (2 * k, KEYS[(2 * k + 1) % ACCOUNTS][1], 0),
                          "new": (k, covenants.key(f"l2 new {k}")[1], 0),
                          "same pair": (0, KEYS[1][1], k)}[kind]
        sig = sign_schnorr(KEYS[frm][0], ledger.transfer_msg(b.bid, frm, to, 1_000, nonce), aux=bytes(32))
        batch.transfers.append((frm, to, 1_000, nonce, sig))
    args = (b.bid, t0, b.head.utxo.value, 0, batch)
    _, tr = ledger.run_program(*args)
    S, spent, _ = b.settle_tx(tr, [], [], w, height=101)
    run = measure_tx(S, spent)
    assert not run.get("error"), run
    return S.get_weight(), run["varops"], len(tr.da), steps(ledger.encode(*args))


if __name__ == "__main__":
    covenants.use_side_system(ledger.REQ_LEN, None)
    base = settle(0, "different")
    print(f"{ACCOUNTS} accounts at genesis; the empty settlement: {base[0]:,} WU, {base[1]:,} varops, {base[3]:,} steps")
    print("transfers  kind         +WU  +WU each  +varops each  DA bytes  +steps each")
    for kind in ("different", "new", "same pair"):
        for n in (1, 10, 50):
            wu, varops, da, st = settle(n, kind)
            print(f"{n:9}  {kind:10} {wu - base[0]:5} {(wu - base[0]) / n:9.1f} {(varops - base[1]) / n:13,.0f} {da:9} "
                  f"{(st - base[3]) / n:12,.0f}")
