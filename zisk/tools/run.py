#!/usr/bin/env python3
"""Generate the verifier for a last proof, compress it with gsr-tooling, and spend it on the GSR node.

    python3 zisk/tools/run.py                 # the fixture; add --no-regtest to stop at the meter
    python3 zisk/tools/run.py --proof other.bin --stage <provingKey>/zisk/vadcop_final_compressed

tools/build.sh builds the node, the meter and the gsr CLI. Writes build/zisk-script.hex and build/zisk-report.json.
"""
import argparse
import json
import subprocess
import sys
from pathlib import Path

ZISK = Path(__file__).resolve().parents[1]
ROOT = ZISK.parent
BUILD = ROOT / "build"
sys.path[:0] = [str(ZISK / "verifier"), str(ZISK / "tools"), str(ROOT / "tools")]

import extract  # noqa: E402
import generate as g  # noqa: E402
import node  # noqa: E402
import reference as ref  # noqa: E402


def gsr(*args) -> str:
    run = subprocess.run([str(BUILD / "tools/bin/gsr"), *map(str, args)], capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError(f"gsr {args}: {run.stdout}{run.stderr}")
    return run.stdout.strip()


def compress(plain: bytes) -> bytes:
    src, out = BUILD / "zisk-plain.hex", BUILD / "zisk-script.hex"
    src.write_text(plain.hex())
    gsr("compress", src, "-o", out)
    assert gsr("unroll", out) == gsr("unroll", src), "compression changed the unrolled script"
    return bytes.fromhex(out.read_text().strip())


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--proof", type=Path, default=ZISK / "fixtures/proof.bin")
    ap.add_argument("--stage", type=Path, help="the last stage's key folder (default: fixtures/circuit.json)")
    ap.add_argument("--no-regtest", action="store_true")
    args = ap.parse_args()

    circuit = extract.extract(args.stage) if args.stage else ref.load_circuit()
    data = args.proof.read_bytes()
    ref.verify(circuit, data)
    proof = ref.split(data, ref.Shape(circuit))
    plain = g.generate_script(g.Gen(circuit, proof["publics"], proof["trees"][0]["top"]))
    witness = g.build_witness(circuit, data)
    script = compress(plain)
    m = node.meter(node.spend(script, witness))
    report = {"plain_script_bytes": len(plain), "script_bytes": len(script), "witness_items": len(witness),
              "witness_bytes": sum(map(len, witness)), "gsr_check": gsr("check", BUILD / "zisk-script.hex"),
              **m, "varops_share_of_budget": round(m["varops"] / m["varops_budget"], 4)}
    if not args.no_regtest:
        with node.Regtest() as rt:
            tx = node.spend(script, witness, *rt.fund(script))
            accept = rt.rpc("testmempoolaccept", [tx["hex"]])[0]
            report["regtest"] = {"mempool_allowed": accept["allowed"], "reject_reason": accept.get("reject-reason")}
            if accept["allowed"]:
                sent = rt.rpc("sendrawtransaction", tx["hex"])
                block = rt.mine(1, node.taproot(script)[0])[0]
                report["regtest"]["mined"] = sent in rt.rpc("getblock", block)["tx"]
    text = json.dumps(report, indent=1)
    (BUILD / "zisk-report.json").write_text(text + "\n")
    print(text)
    sys.exit(not (m["ok"] and (args.no_regtest or report["regtest"].get("mined"))))


if __name__ == "__main__":
    main()
