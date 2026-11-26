#!/usr/bin/env python3
"""The verifier with its stack code written by gsr-tooling's `gsr schedule` instead of the generator's stack model.

The generator records its program of named operations (verifier/program.py): the same opcodes on the same values
as the hand-scheduled script. This tool cuts that program into pieces of a few operations, fixes the stack layout
at each cut, lets `gsr schedule` write each piece, and joins them:

- A piece starts on the top items of the stack that it reads near the top (fewer than DMAX deep); values it reads
  from deeper are copied (`PICK`) or, at their last read, moved (`ROLL`) on top first.
- It ends with the values it kept in their old order, then its new values that are read later, the one read
  soonest on top. Before a `raw` line (branches and computed `PICK`s, which the search does not take) it ends with
  that line's operands on top, in order.
- Macro calls are stand-ins in the pieces (a unique push and `RSHIFT`s with the call's stack effect) and become
  `OP_CALLMACRO` afterwards. The query body is scheduled once and declared as one macro, as in the generator.

The joined script is then checked as a whole against the program with `gsr schedule --verify`, so neither the
cuts nor the stand-ins have to be trusted.

    python3 tools/tool_schedule.py [--ops N] [--dmax N] [--beam B] [--jobs N]
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "verifier"), str(ROOT / "tools")]
import generate as g  # noqa: E402
import program as pr  # noqa: E402
import reference as ref  # noqa: E402
from script import OPS, Script, compact  # noqa: E402

GSR = os.environ.get("GSR", str(ROOT / "build/tools-new/bin/gsr"))
CACHE = ROOT / "build/pieces"
MARK = b"\xfa\xce"


class Seq:
    """One straight sequence of recorded entries (setup and the query loop, or the query body)."""

    def __init__(self, entries: list, init: list, ids) -> None:
        drop = bytes([OPS["DROP"]])
        self.entries = [("drop", e[1][0]) if e[0] not in ("drop", "call") and e[2] == drop and not e[0] else e
                        for e in entries]
        self.init, self.id = [ids(v) for v in init], ids


def is_raw(code: bytes) -> bool:
    return bool(pr.OPAQUE & set(pr.tokens(code)))


class Builder:
    def __init__(self, ops: int, dmax: int, beam: str) -> None:
        self.ops, self.dmax, self.beam = ops, dmax, beam
        self.pieces: list[tuple[str, str]] = []  # (key, program text)
        self.stand_ins: dict = {}  # marker -> (macro index, bytes before it, bytes after it)
        self.names: dict[int, str] = {}

    def name(self, v: int) -> str:
        return self.names.setdefault(v, f"v{v}")

    def stand_in(self, fid: int, pops: int, pushes: int) -> str:
        """Instructions with the stack effect of macro `fid`: a unique marker, CAT and SHA256 (32 bytes, so the
        size analysis assumes nothing about the result). `substitute` turns them into OP_CALLMACRO."""
        def mark(before: bytes, after: bytes) -> str:
            m = MARK + len(self.stand_ins).to_bytes(3, "big") + b"\x5a"
            self.stand_ins[m] = (fid, before, after)
            return "0x" + m.hex()
        cat, sha, dup, swap = (bytes([OPS[n]]) for n in ("CAT", "SHA256", "DUP", "SWAP"))
        if (pops, pushes) == (0, 1):
            return f"{mark(b'', sha)} SHA256"
        if (pops, pushes) == (1, 1):
            return f"{mark(b'', cat + sha)} CAT SHA256"
        if (pops, pushes) == (2, 1):
            return f"CAT {mark(cat, cat + sha)} CAT SHA256"
        if (pops, pushes) == (1, 2):
            second = MARK + (len(self.stand_ins) + 1).to_bytes(3, "big") + b"\x5a"
            first = mark(dup, cat + sha + swap + bytes([len(second)]) + second + cat + sha)
            self.stand_ins[second] = None  # part of the first
            return f"DUP {first} CAT SHA256 SWAP 0x{second.hex()} CAT SHA256"
        raise ValueError((fid, pops, pushes))

    def piece(self, ins: list[int], outs: list[int], lines: list[str]) -> int:
        text = "\n".join([f"in {' '.join(map(self.name, ins))}", f"out {' '.join(map(self.name, outs))}", *lines])
        key = hashlib.sha256((text + self.beam).encode()).hexdigest()[:24]
        self.pieces.append((key, text + "\n"))
        return len(self.pieces) - 1

    def run(self, seq: Seq, final: list[int] | None, persist_at_call=None) -> list:
        """Lay out `seq`; -> a list of parts: bytes (glue) or int (a piece to schedule)."""
        ent, vid = seq.entries, seq.id
        uses: dict[int, list[int]] = {}
        for i, e in enumerate(ent):
            if e[0] == "drop":
                continue
            reads = [vid(v) for v in (e[2] if e[0] == "call" else e[1])]
            for v in reads:
                uses.setdefault(v, []).append(i)
        end = len(ent)
        for v in final or []:
            uses.setdefault(v, []).append(end)

        def next_use(v: int, after: int) -> int | None:
            for i in uses.get(v, []):
                if i >= after:
                    return i
            return None

        stack = list(seq.init)
        parts: list = []

        def depth(v: int) -> int:
            return len(stack) - 1 - max(i for i, x in enumerate(stack) if x == v)

        def fetch(v: int, keep: bool) -> None:
            d = depth(v)
            s = Script()
            if keep:
                if d == 0:
                    s.op("DUP")
                elif d == 1:
                    s.op("OVER")
                else:
                    s.int(d).op("PICK")
                stack.append(v)
            else:
                if d == 1:
                    s.op("SWAP")
                elif d == 2:
                    s.op("ROT")
                elif d > 2:
                    s.int(d).op("ROLL")
                del stack[len(stack) - 1 - d]
                stack.append(v)
            parts.append(bytes(s.code))

        i = 0
        while i < end:
            e = ent[i]
            if e[0] == "call":
                parts.append(("call", i))
                persist_at_call(stack, e, i)
                i += 1
                continue
            if e[0] == "drop":
                i += 1
                continue
            results, operands, code, fid = (e + (None,))[:4]
            if is_raw(code):
                ops = [vid(v) for v in operands]
                if stack[len(stack) - len(ops):] != ops:
                    for k, v in enumerate(ops):
                        fetch(v, keep=next_use(v, i + 1) is not None or v in ops[k + 1:])
                parts.append(bytes(code))
                del stack[len(stack) - len(ops):]
                stack.extend(vid(v) for v in results)
                i += 1
                continue
            # a window of up to self.ops operations, ending before a raw line or a call
            j, n = i, 0
            while j < end and n < self.ops:
                ej = ent[j]
                if ej[0] == "call" or (ej[0] != "drop" and is_raw(ej[2])):
                    break
                n += ej[0] != "drop"
                j += 1
            window = [x for x in ent[i:j] if x[0] != "drop"]
            barrier = ent[j] if j < end and ent[j][0] not in ("call", "drop") and is_raw(ent[j][2]) else None
            made, needed = set(), []
            for x in window:
                operands = list(map(vid, x[1]))
                for v in operands:
                    if v not in made and v not in needed:
                        needed.append(v)
                made.update(v for v in map(vid, x[0]) if v not in operands)  # not what an op leaves in place
            top = [vid(v) for v in barrier[1]] if barrier else []
            for v in top:
                if v not in made and v not in needed:
                    needed.append(v)
            near = [v for v in needed if v in stack and depth(v) < self.dmax]
            region = max((depth(v) for v in near), default=-1) + 1
            ins = stack[len(stack) - region:] if region else []
            after = j + (barrier is not None)
            # operands that the raw line leaves in place need no second copy
            through = {vid(v) for v in barrier[0]} & set(top) if barrier else set()
            fetched = 0
            for v in needed:
                if v in ins:
                    continue
                assert v in stack, ("value not on the stack", v, i)
                fetch(v, keep=next_use(v, after) is not None and v not in through)
                fetched += 1
            ins = stack[len(stack) - region - fetched:]
            del stack[len(stack) - region - fetched:]
            live = lambda v: next_use(v, after) is not None  # noqa: E731
            kept = [v for k, v in enumerate(ins) if k < region and live(v) and v not in ins[:k] and v not in through]
            new = sorted({v for v in made if live(v)} - set(kept) - through, key=lambda v: -next_use(v, after))
            outs = kept + new + top
            lines = []
            for x in window:
                results, operands, code, fid = (x + (None,))[:4]
                res = [self.name(vid(v)) for v in results]
                ops = [self.name(vid(v)) for v in operands]
                ins_text = self.stand_in(fid, len(operands), len(results)) if fid is not None else \
                    " ".join(pr.tokens(code))
                lines.append(f"{' '.join(res)} = {' '.join(ops)} : {ins_text}" if res else
                             f"= {' '.join(ops)} : {ins_text}")
            read = {vid(v) for x in window for v in x[1]}
            lines += [f"drop {self.name(v)}" for v in sorted(made - read - set(outs))]
            parts.append(self.piece(ins, outs, lines))
            stack.extend(outs)
            i = j
        return parts, stack

    def schedule_all(self, jobs: int) -> dict[int, bytes]:
        CACHE.mkdir(parents=True, exist_ok=True)

        def one(k: int) -> bytes:
            key, text = self.pieces[k]
            out = CACHE / f"{key}.hex"
            if not out.exists():
                src = CACHE / f"{key}.txt"
                src.write_text(text)
                p = subprocess.run([GSR, "schedule", str(src), "--beam", self.beam, "-o", str(out)],
                                   capture_output=True, text=True)
                if p.returncode:
                    raise RuntimeError(f"piece {k} ({src}): {p.stderr.strip()}")
            return bytes.fromhex(out.read_text().strip())

        with ThreadPoolExecutor(jobs) as pool:
            return dict(enumerate(pool.map(one, range(len(self.pieces)))))


def substitute(code: bytes, stand_ins: dict) -> bytes:
    """Replace each stand-in (see Builder.stand_in) with OP_CALLMACRO."""
    out, i = bytearray(), 0
    push = bytes([len(MARK) + 4])  # the markers are 6 bytes
    while i < len(code):
        if code[i:i + 1] == push and code[i + 1:i + 3] == MARK:
            fid, before, after = stand_ins[code[i + 1:i + 7]]
            assert out.endswith(before) and code[i + 7:i + 7 + len(after)] == after, "a stand-in was split"
            del out[len(out) - len(before):]
            out += bytes([OPS["CALLMACRO"]]) + compact(fid)
            i += 7 + len(after)
            continue
        b = code[i]
        n = 1 + (b if 1 <= b <= 75 else 0)
        if b == 0x4C:
            n = 2 + code[i + 1]
        elif b == 0x4D:
            n = 3 + int.from_bytes(code[i + 1:i + 3], "little")
        elif b == 0x4E:
            n = 5 + int.from_bytes(code[i + 1:i + 5], "little")
        elif b == OPS["CALLMACRO"]:
            n = 2
        out += code[i:i + n]
        i += n
    return bytes(out)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--ops", type=int, default=12, help="operations per piece")
    ap.add_argument("--dmax", type=int, default=8, help="values read from at most this deep start a piece")
    ap.add_argument("--beam", default="300,1000,3000")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("-o", default=str(ROOT / "build/tool-plain.hex"))
    args = ap.parse_args()

    receipt = json.loads((ROOT / "fixtures/receipt.json").read_text())
    gen = g.Gen(g.Statement(receipt), ref.load_circuit(), record=True)
    gen.generate(gen.generate()[1])  # the second pass consumes values at their last read, as the queries expect
    main_rec, ok, init = gen.program
    body_rec, body_init = gen.body_program

    ids: dict[int, int] = {}
    keep = []

    def vid(v) -> int:
        v = v.value()
        if id(v) not in ids:
            ids[id(v)] = len(ids)
            keep.append(v)
        return ids[id(v)]

    b = Builder(args.ops, args.dmax, args.beam)
    persist_layout: list = []
    q_seen = [0]

    def at_call(stack: list, e: tuple, i: int) -> None:
        call_stack = [vid(v) for v in e[2]]
        k = len(body_init)
        top = call_stack[len(call_stack) - k:]
        persist = top[len(g.QUERY_ITEMS):-1]
        mine = stack[len(stack) - len(persist) - 1:-1]
        assert stack[-1] == top[-1], "the query position is not on top"
        if sorted(mine) != sorted(persist):
            ps = set(persist)
            raise AssertionError(("the persistent values differ from the generator's",
                                  [keep[v].tag for v in persist if v not in stack],
                                  [keep[v].tag for v in stack[-len(persist) - 1:-1] if v not in ps]))
        if not persist_layout:
            persist_layout.extend(mine)
        assert mine == persist_layout, "the persistent block moved between queries"
        assert stack[len(stack) - len(persist) - 1 - len(g.QUERY_ITEMS):len(stack) - len(persist) - 1] == \
            top[:len(g.QUERY_ITEMS)], "the query's witness items are not below the persistent block"
        del stack[len(stack) - k:]
        stack.extend(mine)
        q_seen[0] += 1

    # main: entries up to the final drops; the final drops and `1` are written directly
    last_call = max(i for i, e in enumerate(main_rec) if e[0] == "call")
    main_seq = Seq(main_rec[:last_call + 1], init, vid)
    main_parts, main_stack = b.run(main_seq, None, at_call)
    assert q_seen[0] == ref.QUERIES

    # body: persistent values by the main layout
    body_ids = [vid(v) for v in body_init]
    persist_ids = body_ids[len(g.QUERY_ITEMS):-1]
    pos = {v: k for k, v in enumerate(persist_layout)}
    ordered = body_ids[:len(g.QUERY_ITEMS)] + sorted(persist_ids, key=pos.__getitem__) + body_ids[-1:]
    body_seq = Seq(body_rec, [], vid)
    body_seq.init = ordered
    body_parts, body_stack = b.run(body_seq, persist_layout)
    print(f"{len(b.pieces)} pieces; scheduling", file=sys.stderr)
    code = b.schedule_all(args.jobs)

    def join(parts: list) -> bytes:
        out = bytearray()
        for p in parts:
            if isinstance(p, int):
                out += code[p]
            elif isinstance(p, tuple):
                out += bytes([OPS["CALLMACRO"]]) + compact(g.FN_QUERY)
            else:
                out += p
        return bytes(out)

    if body_stack != persist_layout:
        extra = [(k, keep[v].tag) for k, v in enumerate(body_stack) if v not in set(persist_layout)]
        raise AssertionError(("the query body does not end on the persistent block", len(body_stack),
                              len(persist_layout), extra[:20], body_stack[:len(persist_layout)] == persist_layout))
    body = substitute(join(body_parts), b.stand_ins)
    main_code = substitute(join(main_parts), b.stand_ins)
    main_code += bytes(Script().drop_n(len(main_stack)).int(1).code)
    script = Script()
    for fid in sorted(gen.used):
        body_ops = gen.used[fid]
        if fid == g.FN_QUERY:
            script.code += bytes([OPS["MACRO"]]) + compact(len(body)) + body
        else:
            script.macro(bytes((body_ops if isinstance(body_ops, Script) else g.assemble(body_ops)).code))
    script.code += main_code
    Path(args.o).write_text(bytes(script.code).hex())
    Path(ROOT / "build/program.txt").write_text(pr.program(gen))
    def split(parts: list) -> dict:
        glue = sum(len(p) for p in parts if isinstance(p, bytes))
        return {"pieces": len(substitute(b"".join(code[p] for p in parts if isinstance(p, int)), b.stand_ins)),
                "fetches_and_raw": glue}
    print(json.dumps({"bytes": len(script.code), "query_body": len(body), "main": len(main_code),
                      "pieces": len(b.pieces), "body_parts": split(body_parts), "main_parts": split(main_parts)}))


if __name__ == "__main__":
    main()
