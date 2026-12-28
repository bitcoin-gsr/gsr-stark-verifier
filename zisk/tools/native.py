#!/usr/bin/env python3
"""Check a last proof with pil2-proofman's own verifier (C++), built with the patch in zisk/.

    python3 zisk/tools/native.py <proofman-cli> <provingKey>/zisk/vadcop_final_compressed [proof]

ZisK saves the proof in its own container; `proofman-cli verify-stark` reads pil2-proofman's.
"""
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def container(data: bytes) -> bytes:
    """pil2-proofman's VadcopFinalProof: the proof's words, the publics, compressed, the key's hash family."""
    n = struct.unpack_from("<Q", data, 8)[0]
    publics, body = data[16:16 + 8 * n], data[16 + 8 * n:-80]
    return (struct.pack("<Q", len(body) // 8) + body + struct.pack("<Q", n) + publics + b"\x01"
            + struct.pack("<Q", 6) + b"blake3")


def verify(cli: str, stage: Path, data: bytes) -> bool:
    with tempfile.NamedTemporaryFile(suffix=".bin") as f:
        f.write(container(data))
        f.flush()
        run = subprocess.run([cli, "verify-stark", "-p", f.name, "-k", f"{stage / stage.name}.verkey.json"],
                             capture_output=True, text=True)
    if "was verified" not in run.stdout and "was not verified" not in run.stdout:
        raise RuntimeError(run.stdout + run.stderr)
    return run.returncode == 0


if __name__ == "__main__":
    proof = Path(sys.argv[3]) if len(sys.argv) > 3 else ROOT / "fixtures/proof.bin"
    ok = verify(sys.argv[1], Path(sys.argv[2]), proof.read_bytes())
    print("verified" if ok else "refused")
    sys.exit(not ok)
