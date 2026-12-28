"""RegScript's tools, from a checkout of github.com/JeremyRubin/regscript that REGSCRIPT names: its assembler
(web/editor/assembly.mjs, run by node) and its Python reference interpreter (demo/register_vm.py)."""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True                      # nothing is written into the checkout
REPO = Path(os.environ["REGSCRIPT"])
sys.path.insert(0, str(REPO / "demo"))

_JS = """
import {assembleWithMap} from %r;
let src = "";
process.stdin.setEncoding("utf8");
for await (const chunk of process.stdin) src += chunk;
try {
    const out = assembleWithMap(src);
    const lines = Array.from(out.bytes, (_, k) => out.sourceLineAt(k) ?? 0);
    process.stdout.write(JSON.stringify({hex: Buffer.from(out.bytes).toString("hex"), lines}));
} catch (e) { console.error(`line ${e.line}: ${e.message}`); process.exit(1); }
"""


def assemble(text: str, lines: bool = False):
    """The program's bytes; with lines, also the source line of each byte (0: none)."""
    js = _JS % (REPO / "web/editor/assembly.mjs").as_uri()
    r = subprocess.run(["node", "--input-type=module", "-e", js], input=text, capture_output=True, text=True)
    if r.returncode:
        raise ValueError(r.stderr.strip())
    out = json.loads(r.stdout)
    return (bytes.fromhex(out["hex"]), out["lines"]) if lines else bytes.fromhex(out["hex"])


def spend(program: bytes):
    """A one-input transaction that spends a P2MR output of the program alone (depth zero) back to itself."""
    from fips205_spend import make_p2mr_transaction
    from register_vm import DEQUE_LEAF_VERSION
    return make_p2mr_transaction(program, None, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None, output_scriptpubkey=None)


def compact(n: int) -> bytes:
    return bytes([n]) if n < 253 else b"\xfd" + n.to_bytes(2, "little") if n < 1 << 16 else b"\xfe" + n.to_bytes(4, "little")


def witness(program: bytes, stream: bytes, tx) -> bytes:
    """The input's witness as it is serialized: the stream, the program, the control block."""
    return b"\x03" + b"".join(compact(len(x)) + x for x in (stream, program, tx.control_block))


def run(program: bytes, stream: bytes, ticks: int = None):
    """Executes the program on the stream: the interpreter's receipt, or its ScriptFailure. ticks: the balance,
    in place of the one the witness's size or the program's BUDGET gives."""
    from register_vm import execute_register
    tx = spend(program)
    return execute_register(program, [stream], tx.control_block, sighash_context=tx.context, compute_ticks=ticks)


def where(error: Exception) -> tuple:
    """Of a failed run: (the offset of the instruction that failed, the machine), for debugging."""
    tb, found = error.__traceback__, (None, None)
    while tb:
        loc = tb.tb_frame.f_locals
        if tb.tb_frame.f_code.co_name == "run" and "position" in loc:
            found = (loc["position"], loc["self"])
        tb = tb.tb_next
    return found
