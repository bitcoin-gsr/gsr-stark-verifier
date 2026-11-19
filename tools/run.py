#!/usr/bin/env python3
"""Generate the verifier for the pinned receipt, shrink it with gsr-tooling, and spend it on the GSR node.

    python3 tools/run.py               # generate, gsr compress, gsr check, meter, mine on regtest
    python3 tools/run.py --plain       # measure the generator's output without compression
    python3 tools/run.py --anchor      # gsr anchor before gsr compress: smaller, more varops, minutes to build
    python3 tools/run.py --no-regtest  # meter only

Steps:
1. verifier/generate.py emits the plain script (stdlib Python) and the witness for fixtures/.
2. `gsr compress` moves repeated instruction sequences into reusable macros; the result unrolls to exactly the
   script it was given, which is checked with `gsr unroll`. With --anchor, `gsr anchor` first rewrites deep stack
   reads as reads from the stack bottom, which repeat more often (it proves the rewrite safe by static stack
   analysis). Results are cached in build/ by the plain script's hash. `gsr check` then checks the final script.
3. The meter runs the complete spend through Core's interpreter: weight, varops budget, varops, stack peaks.
4. A throwaway regtest node with Tapleaf 0xC2 active funds the output, accepts the spend into its mempool under
   standard policy, and mines it.

Writes build/verifier.json (script + witness) and build/report.json.
"""
import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "verifier"), str(ROOT / "tools")]

import generate as g  # noqa: E402
import node  # noqa: E402
import reference as ref  # noqa: E402

BUILD = ROOT / "build"
GSR = BUILD / "tools/bin/gsr"


def gsr(*args: str) -> tuple[str, str]:
    """Run the gsr CLI; -> (stdout, stderr). anchor and compress print a JSON summary on stderr."""
    proc = subprocess.run([str(GSR), *args], capture_output=True, text=True)
    if proc.returncode:
        raise RuntimeError(f"gsr {' '.join(args)}: {proc.stdout}{proc.stderr}")
    return proc.stdout.strip(), proc.stderr.strip()


def cached(step: str, args: list[str], src: Path, dst: Path) -> dict:
    """Run `gsr <step> src -o dst` unless dst exists; -> its JSON summary (or {} when cached)."""
    if dst.exists():
        return {}
    return json.loads(gsr(step, *args, str(src), "-o", str(dst))[1])


def shrink(plain: bytes, anchor: bool) -> tuple[bytes, dict]:
    key = hashlib.sha256(plain).hexdigest()[:16]
    src = BUILD / f"plain-{key}.hex"
    src.write_text(plain.hex())
    log = {}
    if anchor:
        anchored = BUILD / f"anchored-{key}.hex"
        log["anchor"] = cached("anchor", [], src, anchored)
        src = anchored
    out = BUILD / f"{src.stem}-compressed.hex"
    log["compress"] = cached("compress", [], src, out)
    # The compressed script runs exactly what the script it was made from runs (both fully unrolled).
    assert gsr("unroll", str(out))[0] == gsr("unroll", str(src))[0], "compression changed the unrolled script"
    return bytes.fromhex(out.read_text().strip()), {k: v for k, v in log.items() if v}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--plain", action="store_true", help="measure the uncompressed script")
    mode.add_argument("--anchor", action="store_true", help="gsr anchor before gsr compress")
    ap.add_argument("--no-regtest", action="store_true", help="skip the regtest spend")
    args = ap.parse_args()

    receipt = json.loads((ROOT / "fixtures/receipt.json").read_text())
    seal = (ROOT / "fixtures/seal.bin").read_bytes()
    ref.verify_receipt(receipt, seal)  # the reference verifier accepts the fixture

    if not GSR.exists() and not args.plain:
        sys.exit("build/tools/bin/gsr is missing: run tools/build.sh, or pass --plain")

    plain = bytes(g.generate_script(receipt)[0].code)
    witness = g.build_witness(g.Gen(g.Statement(receipt), ref.load_circuit()), receipt, seal)
    BUILD.mkdir(exist_ok=True)
    script, shrink_log = (plain, {}) if args.plain else shrink(plain, args.anchor)
    (BUILD / "script.hex").write_text(script.hex())
    check = gsr("check", str(BUILD / "script.hex"))[0] if GSR.exists() else "skipped (gsr not built)"
    (BUILD / "verifier.json").write_text(json.dumps({
        "plain_sha256": hashlib.sha256(plain).hexdigest(), "anchored": args.anchor,
        "script": script.hex(), "witness": [w.hex() for w in witness]}))

    tx = node.spend(script, witness)
    m = node.meter(tx)
    report = {
        "script": "plain" if args.plain else "gsr anchor + gsr compress" if args.anchor else "gsr compress",
        "plain_script_bytes": len(plain), "script_bytes": len(script),
        "witness_items": len(witness), "witness_bytes": sum(map(len, witness)),
        "gsr_check": check, **{k: v for k, v in m.items() if k != "script_bytes"},
        "varops_share_of_budget": round(m["varops"] / m["varops_budget"], 4),
    }
    assert m["transaction_weight"] == tx["weight"] and m["varops_budget"] == tx["varops_budget"]
    if shrink_log:
        report["shrink"] = shrink_log

    if not args.no_regtest:
        with node.Regtest() as rt:
            txid, vout, value = rt.fund(script)
            tx = node.spend(script, witness, txid, vout, value)
            decoded = rt.rpc("decoderawtransaction", tx["hex"])
            accept = rt.rpc("testmempoolaccept", [tx["hex"]])[0]
            regtest = {"node_version": rt.rpc("getnetworkinfo")["subversion"], "weight": decoded["weight"],
                       "mempool_allowed": accept["allowed"], "reject_reason": accept.get("reject-reason")}
            if accept["allowed"]:
                sent = rt.rpc("sendrawtransaction", tx["hex"])
                block = rt.mine(1, node.taproot(script)[0])[0]
                regtest.update(txid=sent, mined=sent in rt.rpc("getblock", block)["tx"],
                               height=rt.rpc("getblockcount"))
            report["regtest"] = regtest

    (BUILD / "report.json").write_text(json.dumps(report, indent=1) + "\n")
    print(json.dumps(report, indent=1))
    ok = m["ok"] and m["transaction_weight"] <= 400_000 and (args.no_regtest or report["regtest"].get("mined"))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
