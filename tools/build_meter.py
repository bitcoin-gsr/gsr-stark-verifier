#!/usr/bin/env python3
"""Build build/node/bin/meter: tools/meter.cpp plus a copy of the node's interpreter.cpp with two observational
hooks (count OP_SHA256; record stack peaks before Core's own size check), linked against the node's libraries.
Run after the node build (tools/build-node.sh calls it)."""
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC, OUT = ROOT / "build/node-src", ROOT / "build/node"

source = (SRC / "src/script/interpreter.cpp").read_text()
start = source.index("static bool EvalTapleaf0xC2Impl(")
head, body = source[:start], source[start:]


def hook(needle: str, before: str = "", after: str = "") -> None:
    global body
    assert body.count(needle) == 1, needle
    body = body.replace(needle, before + needle + after)


hook("            if (!executing && !(OP_IF <= opcode && opcode <= OP_ENDIF)) continue;\n",
     after="            if (opcode == OP_SHA256) ++measurements.sha256_calls;\n")
hook("            // Size limits\n            if (stack.size() + altstack.size() > MAX_TAPLEAF_0XC2_STACK_SIZE) {",
     before="""            measurements.peak_entries = std::max<uint64_t>(measurements.peak_entries, stack.size() + altstack.size());
            measurements.peak_payload = std::max<uint64_t>(measurements.peak_payload, stack.GetTotalSize() + altstack.GetTotalSize());
            measurements.peak_element = std::max<uint64_t>(measurements.peak_element, std::max(stack.GetMaxElementSize(), altstack.GetMaxElementSize()));
""")
work = ROOT / "build/meter"
work.mkdir(parents=True, exist_ok=True)
(work / "interpreter-instrumented.cpp").write_text(head + body)

cmd = ["c++", "-std=c++20", "-O2", str(ROOT / "tools/meter.cpp"), "-o", str(OUT / "bin/meter")]
for inc in (work, OUT / "src", SRC / "src", SRC / "src/univalue/include", SRC / "src/secp256k1/include"):
    cmd.append(f"-I{inc}")
# Dependants precede their dependencies.
for lib in ("lib/libbitcoin_common.a", "lib/libbitcoin_util.a", "lib/libbitcoin_clientversion.a",
            "lib/libbitcoin_consensus.a", "lib/libbitcoin_crypto.a", "src/secp256k1/lib/libsecp256k1.a",
            "src/univalue/libunivalue.a"):
    cmd.append(str(OUT / lib))
subprocess.run(cmd, check=True)
print(OUT / "bin/meter")
