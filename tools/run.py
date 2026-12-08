#!/usr/bin/env python3
"""Generate the verifier for the pinned receipt, compress it with gsr-tooling, and spend it on the GSR node.

    python3 tools/run.py               # generate, gsr compress, gsr check, meter, mine on regtest
    python3 tools/run.py --plain       # measure the generator's output without compression
    python3 tools/run.py --no-regtest  # meter only
    python3 tools/run.py --script build/tool.hex --as-is  # spend a script compiled by gsr build instead
    python3 tools/run.py --journal-digest  # the verifier for the fixture's guest, journal digest on the stack

Steps:
1. verifier/generate.py emits the plain script (stdlib Python) and the witness for fixtures/.
2. `gsr compress` moves repeated instruction sequences into reusable macros; the result unrolls to exactly the
   script it was given, which is checked with `gsr unroll`. The result is cached in build/ by the plain script's
   hash. `gsr check` then checks the final script, and `gsr schedule --verify` checks that it computes the
   generator's program (build/verifier.gsr, expanded by `gsr build --program`).
3. The meter runs the complete spend through Core's interpreter: weight, varops budget, varops, stack peaks.
4. A throwaway regtest node with Tapleaf 0xC2 active funds the output, accepts the spend into its mempool under
   standard policy, and mines it.

Writes build/verifier.json (script + witness) and build/report.json.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "verifier"), str(ROOT / "tools")]

import generate as g  # noqa: E402
import node  # noqa: E402
import program as pr  # noqa: E402
import reference as ref  # noqa: E402

BUILD = ROOT / "build"
GSR = Path(os.environ.get("GSR", BUILD / "tools/bin/gsr"))


def gsr(*args: str) -> tuple[str, str]:
    """Run the gsr CLI; -> (stdout, stderr). compress prints a JSON summary on stderr."""
    proc = subprocess.run([str(GSR), *args], capture_output=True, text=True)
    if proc.returncode:
        raise RuntimeError(f"gsr {' '.join(args)}: {proc.stdout}{proc.stderr}")
    return proc.stdout.strip(), proc.stderr.strip()


def compress(plain: bytes) -> tuple[bytes, dict]:
    """`gsr compress`, cached by the plain script's hash; -> (script, gsr's JSON summary, or {} when cached)."""
    key = hashlib.sha256(plain).hexdigest()[:16]
    BUILD.mkdir(exist_ok=True)
    src, out = BUILD / f"plain-{key}.hex", BUILD / f"plain-{key}-compressed.hex"
    src.write_text(plain.hex())
    log = {} if out.exists() else json.loads(gsr("compress", str(src), "-o", str(out))[1])
    # The compressed script runs exactly what the plain script runs (both fully unrolled).
    assert gsr("unroll", str(out))[0] == gsr("unroll", str(src))[0], "compression changed the unrolled script"
    return bytes.fromhex(out.read_text().strip()), log


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--plain", action="store_true", help="measure the uncompressed script")
    ap.add_argument("--no-regtest", action="store_true", help="skip the regtest spend")
    ap.add_argument("--script", help="a script (hex) to spend instead of the generator's")
    ap.add_argument("--as-is", action="store_true", help="do not compress --script, as `gsr build` already did")
    ap.add_argument("--journal-digest", action="store_true",
                    help="verify the fixture's guest image with the journal digest as the top stack item")
    args = ap.parse_args()

    receipt = json.loads((ROOT / "fixtures/receipt.json").read_text())
    seal = (ROOT / "fixtures/seal.bin").read_bytes()
    ref.verify_receipt(receipt, seal)  # the reference verifier accepts the fixture

    if not GSR.exists() and not args.plain:
        sys.exit("build/tools/bin/gsr is missing: run tools/build.sh, or pass --plain")

    statement = g.Statement(receipt, bytes.fromhex(receipt["claim"]["pre"]) if args.journal_digest else None)
    gen = g.Gen(statement, ref.load_circuit(), record=True)
    plain = bytes(gen.generate(gen.generate()[1])[0].code)
    if args.script:
        plain = bytes.fromhex(Path(args.script).read_text().strip())
    witness = g.build_witness(g.Gen(statement, ref.load_circuit()), receipt, seal)
    if args.journal_digest:
        witness.append(bytes.fromhex(receipt["claim"]["journal_digest"]))
    script, compress_log = (plain, {}) if args.plain or args.as_is else compress(plain)
    (BUILD / "script.hex").write_text(script.hex())
    check = gsr("check", str(BUILD / "script.hex"))[0] if GSR.exists() else "skipped (gsr not built)"
    program_check = "skipped (gsr not built)"
    if GSR.exists():
        # The script applies exactly the generator's operations to the same values (fails otherwise).
        (BUILD / "verifier.gsr").write_text(pr.source(gen))
        gsr("build", str(BUILD / "verifier.gsr"), "--program", "-o", str(BUILD / "program.txt"))
        out = gsr("schedule", str(BUILD / "program.txt"), "--verify", str(BUILD / "script.hex"))[1]
        program_check = "verified" if json.loads(out)["verified"] else out
    (BUILD / "verifier.json").write_text(json.dumps({
        "plain_sha256": hashlib.sha256(plain).hexdigest(),
        "script": script.hex(), "witness": [w.hex() for w in witness]}))

    tx = node.spend(script, witness)
    m = node.meter(tx)
    report = {
        "script": ("plain" if args.plain else "as is" if args.as_is else "gsr compress")
        + (f" of {args.script}" if args.script else "") + (", journal digest on the stack" if args.journal_digest else ""),
        "plain_script_bytes": len(plain), "script_bytes": len(script),
        "witness_items": len(witness), "witness_bytes": sum(map(len, witness)),
        "gsr_check": check, "program_check": program_check, **{k: v for k, v in m.items() if k != "script_bytes"},
        "varops_share_of_budget": round(m["varops"] / m["varops_budget"], 4),
    }
    assert m["transaction_weight"] == tx["weight"] and m["varops_budget"] == tx["varops_budget"]
    if compress_log:
        report["compress"] = compress_log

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
