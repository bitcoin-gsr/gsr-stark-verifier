"""Talk to the pinned GSR node: build the Taproot spend of a Tapleaf 0xC2 script, run it through `bitcoin-util
evalscript` or the meter, and mine it on regtest. Standard library only.

The spend has one input (the script path of a P2TR output whose only leaf is the verifier, under a NUMS internal key)
and one output. Its weight and varops budget follow from the serialized transaction, so they are known before
funding; Core recomputes both (the meter, `decoderawtransaction`, `testmempoolaccept`).
"""
import hashlib
import json
import shutil
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / "build/node/bin"
LEAF_VERSION = 0xC2
# BIP 341's NUMS point: the output can only be spent through the script path.
NUMS = bytes.fromhex("50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0")
SIGNATURE_COST = 500_000  # BIP 440 charges the leaf's commitment check as one signature check
FUNDING_VALUE = 5_000_000_000
FEE = 200_000


# ---- Taproot (BIP 340/341) ----
FP = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def tagged_hash(tag: str, data: bytes) -> bytes:
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + data).digest()


def point_add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    if p[0] == q[0] and (p[1] + q[1]) % FP == 0:
        return None
    if p == q:
        lam = 3 * p[0] * p[0] * pow(2 * p[1], FP - 2, FP) % FP
    else:
        lam = (q[1] - p[1]) * pow(q[0] - p[0], FP - 2, FP) % FP
    x = (lam * lam - p[0] - q[0]) % FP
    return x, (lam * (p[0] - x) - p[1]) % FP


def point_mul(p, k: int):
    r = None
    while k:
        if k & 1:
            r = point_add(r, p)
        p, k = point_add(p, p), k >> 1
    return r


def lift_x(x: int):
    y = pow((x * x * x + 7) % FP, (FP + 1) // 4, FP)
    assert y * y % FP == (x * x * x + 7) % FP
    return x, y if y % 2 == 0 else FP - y


def compact(n: int) -> bytes:
    if n < 253:
        return bytes([n])
    if n <= 0xFFFF:
        return b"\xfd" + n.to_bytes(2, "little")
    return b"\xfe" + n.to_bytes(4, "little")


def taproot(script: bytes) -> tuple[bytes, bytes]:
    """-> (scriptPubKey, control block) for a single-leaf tree."""
    leaf = tagged_hash("TapLeaf", bytes([LEAF_VERSION]) + compact(len(script)) + script)
    tweak = int.from_bytes(tagged_hash("TapTweak", NUMS + leaf), "big")
    assert tweak < N
    q = point_add(lift_x(int.from_bytes(NUMS, "big")), point_mul(G, tweak))
    spk = b"\x51\x20" + q[0].to_bytes(32, "big")
    return spk, bytes([LEAF_VERSION | (q[1] & 1)]) + NUMS


# ---- the spending transaction ----
def spend(script: bytes, witness: list[bytes], txid: str = "00" * 32, vout: int = 0,
          value: int = FUNDING_VALUE) -> dict:
    """Serialize the 1-in/1-out script-path spend. Returns hex, weight and the varops budget Core will derive."""
    spk, control = taproot(script)
    prevout = bytes.fromhex(txid)[::-1] + vout.to_bytes(4, "little")
    body = (compact(1) + prevout + compact(0) + b"\xff\xff\xff\xff"
            + compact(1) + (value - FEE).to_bytes(8, "little") + compact(len(spk)) + spk)
    stack = witness + [script, control]
    wit = compact(len(stack)) + b"".join(compact(len(x)) + x for x in stack)
    version, locktime = (2).to_bytes(4, "little"), bytes(4)
    base = version + body + locktime
    full = version + b"\x00\x01" + body + wit + locktime
    weight = 3 * len(base) + len(full)
    return {"hex": full.hex(), "weight": weight, "varops_budget": 10_000 * weight - SIGNATURE_COST,
            "spent_output": {"value": value, "script_pub_key": spk.hex()}}


# ---- execution ----
def evalscript(script: bytes, witness: list[bytes], budget: int) -> dict:
    """Core's standalone Tapleaf 0xC2 evaluator (no transaction context; the verifier needs none)."""
    request = {"protocol": 1, "sigversion": "tapleaf_0xc2", "script": script.hex(),
               "stack": [x.hex() for x in witness], "varops_budget": budget}
    out = subprocess.run([str(BIN / "bitcoin-util"), "evalscript"], input=json.dumps(request),
                         capture_output=True, text=True, check=True).stdout
    r = json.loads(out)
    return {"ok": r["success"], "error": r["error"], "varops": budget - r["varops-budget-remaining"]}


def meter(tx: dict) -> dict:
    """The same execution inside the transaction, with stack peaks (build/node/bin/meter)."""
    request = {"transaction_hex": tx["hex"], "spent_output": tx["spent_output"]}
    proc = subprocess.run([str(BIN / "meter"), json.dumps(request)], capture_output=True, text=True)
    if not proc.stdout:
        raise RuntimeError(proc.stderr)
    return json.loads(proc.stdout)


# ---- regtest ----
class Regtest:
    """A throwaway regtest node in build/regtest with Tapleaf 0xC2 signalled from genesis."""

    def __init__(self, datadir: Path = ROOT / "build/regtest", rpcport: int = 18943) -> None:
        self.datadir, self.port = datadir, rpcport

    def __enter__(self) -> "Regtest":
        shutil.rmtree(self.datadir, ignore_errors=True)
        self.datadir.mkdir(parents=True)
        subprocess.run([str(BIN / "bitcoind"), "-regtest", f"-datadir={self.datadir}", "-daemonwait", "-server",
                        "-listen=0", f"-rpcport={self.port}", "-vbparams=tapleaf_0xc2:0:3999999999"], check=True,
                       capture_output=True)
        return self

    def __exit__(self, *exc) -> None:
        self.rpc("stop")
        for _ in range(100):
            if not (self.datadir / "regtest/bitcoind.pid").exists():
                break
            time.sleep(0.1)

    def rpc(self, method: str, *args):
        cmd = [str(BIN / "bitcoin-cli"), "-regtest", f"-datadir={self.datadir}", f"-rpcport={self.port}", "-stdin",
               method]
        lines = (a if isinstance(a, str) else json.dumps(a) for a in args)  # -stdin: one argument per line
        proc = subprocess.run(cmd, input="".join(line + "\n" for line in lines), capture_output=True, text=True)
        if proc.returncode:
            raise RuntimeError(f"{method}: {proc.stderr.strip()}")
        try:
            return json.loads(proc.stdout)
        except json.JSONDecodeError:
            return proc.stdout.strip()

    def mine(self, n: int, spk: bytes) -> list[str]:
        return self.rpc("generatetodescriptor", n, f"raw({spk.hex()})")

    def fund(self, script: bytes) -> tuple[str, int, int]:
        """Mine a coinbase to the verifier's output, mature it, and activate Tapleaf 0xC2.
        Returns (txid, vout, value)."""
        spk, _ = taproot(script)
        block = self.mine(1, spk)[0]
        self.mine(100, spk)
        while self.rpc("getdeploymentinfo")["deployments"]["tapleaf_0xc2"]["bip9"]["status"] != "active":
            self.mine(144, spk)
        coinbase = self.rpc("getblock", block, 2)["tx"][0]
        vout = next(i for i, o in enumerate(coinbase["vout"]) if o["scriptPubKey"]["hex"] == spk.hex())
        return coinbase["txid"], vout, round(coinbase["vout"][vout]["value"] * 100_000_000)
