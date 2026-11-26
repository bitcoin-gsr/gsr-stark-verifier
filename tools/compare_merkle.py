#!/usr/bin/env python3
"""One trace-row Merkle check of query 0, written in gsr build's language (gsr/merkle.gsr) and by the generator's
own code (Gen.merkle, with the query body's bit derivation), both run on the node with the fixture's data.

    python3 tools/compare_merkle.py
"""
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
os.chdir(ROOT)
sys.path[:0] = ["verifier", "tools"]
import generate as g, reference as ref, node
from script import Asm, V, assemble
r = json.load(open("fixtures/receipt.json")); seal = open("fixtures/seal.bin", "rb").read()
gen = g.Gen(g.Statement(r), ref.load_circuit())
w = g.build_witness(gen, r, seal)
names = [f"q{q}.{n}" for q in reversed(range(50)) for n in reversed(g.QUERY_ITEMS)] + list(reversed(g.SETUP_ITEMS))
item = dict(zip(names, w))
row, path, top = item["q0.accum"], item["q0.accum_path"], item["accum_top"]
sha = lambda b: hashlib.sha256(b).digest()
leaf = sha(row); tops = {top[32*i:32*i+32]: i for i in range(32)}
pos = None
def walk(node, k, bits):
    global pos
    if k == 15:
        if node in tops: pos = bits + (tops[node] << 15)
        return
    sib = path[32*k:32*k+32]
    walk(sha(node + sib), k + 1, bits); walk(sha(sib + node), k + 1, bits | (1 << k))
walk(leaf, 0, 0)
print("pos", pos)
wit = [top, path, row, pos.to_bytes((pos.bit_length() + 7) // 8, "little")]

def hand(plan=None):
    V.serial = 0
    t, p, rw, ps = V("top"), V("path"), V("accum"), V("pos")
    a = Asm([t, p, rw, ps], plan)
    a.pick(ps); bits = []
    for _ in range(15):
        b = V("bit", 2); a.raw(assemble(["DUP", 1, "AND", 0, "ADD", "SWAP", "2DIV"]), 1, b, V("p")); bits.append(b)
    a.op("DROP", 1)
    a.pick(ps); a.raw(assemble([10, "RSHIFT", 992, "AND"]), 1, V("toff")); toff = a.top()
    gen.merkle(a, rw, p, 15, bits, t, toff)
    for v in [t, p, rw, ps, toff] + bits: a.drop(v)
    a.push(1)
    return a
h = hand(hand().accesses)
hand_plain = bytes(h.s.code)
G = os.environ.get("GSR", "build/tools-new/bin/gsr")
subprocess.run([G, "build", "gsr/merkle.gsr", "-o", "build/merkle.hex"], capture_output=True, check=True)
subprocess.run([G, "build", "gsr/merkle.gsr", "--plain", "-o", "build/merkle-plain.hex"], capture_output=True, check=True)
open("build/merkle-hand.hex", "w").write(hand_plain.hex())
subprocess.run([G, "compress", "build/merkle-hand.hex", "-o", "build/merkle-hand-c.hex"], capture_output=True)
tool = bytes.fromhex(open("build/merkle.hex").read().strip())
toolp = bytes.fromhex(open("build/merkle-plain.hex").read().strip())
handc = bytes.fromhex(open("build/merkle-hand-c.hex").read().strip())
for name, sc in [("hand plain", hand_plain), ("hand compressed", handc), ("gsr build plain", toolp), ("gsr build", tool)]:
    res = node.evalscript(sc, wit, 10**9)
    bad = list(wit); bad[1] = bad[1][:40] + bytes([bad[1][40] ^ 1]) + bad[1][41:]
    rej = node.evalscript(sc, bad, 10**9)
    print(f"{name:16s} {len(sc):4d} B  ok={res['ok']} varops={res['varops']:,}  tampered path rejected={not rej['ok']}")
