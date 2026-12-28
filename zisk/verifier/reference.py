"""Reference verifier for ZisK's last proof (`vadcop_final_compressed`) under SHA-256 and FRI.

A port of pil2-proofman's `stark_verify` for the stage that `proofman-setup script-compressed-final` makes. It is the
specification the Script generator is written against. It differs from pil2-proofman's C++ verifier in two ways, as the
script does:

- They read every hash output as four field elements and reduce each before use; this verifier hashes the raw 32
  bytes on. The two disagree only when a word of an honest digest is p or more, about once in 2^30 digests, and then
  this one refuses. The patched prover's search for the proof of work compares the raw word too, so no honest proof
  is refused there.
- It requires the queried element of the later folds' rows in canonical form, as the prover writes it, because the
  script puts the element it computed there itself.

Field elements in the proof are eight little-endian bytes. A word of p or more stands for its residue; the commitments
bind its bytes, so the prover gains nothing by it.
"""
import hashlib
import json
import struct
from pathlib import Path

import goldilocks as gl
from goldilocks import P

ROOT = Path(__file__).resolve().parents[1]
QUERY_BITS_PER_WORD = 63


class VerifyError(Exception):
    pass


def sha(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def words(data: bytes) -> list[int]:
    return list(struct.unpack(f"<{len(data) // 8}Q", data))


def to_bytes(ws) -> bytes:
    return struct.pack(f"<{len(ws)}Q", *ws)


def exts(data: bytes) -> list[tuple]:
    ws = [x % P for x in words(data)]
    return [tuple(ws[i:i + 3]) for i in range(0, len(ws), 3)]


def load_circuit() -> dict:
    return json.loads((ROOT / "fixtures/circuit.json").read_text())


class Shape:
    """The proof's geometry, from the circuit description."""

    def __init__(self, c: dict) -> None:
        self.n_bits, self.domains, self.cap, self.queries = c["n_bits"], c["domains"], c["last_level"], c["queries"]
        self.publics, self.n_evals = c["publics"], len(c["evals"])
        self.pow_bits, self.points = c["pow_bits"], c["opening_points"]
        self.folds = [a - b for a, b in zip(self.domains, self.domains[1:])]
        self.final = 1 << (self.domains[-1] - (self.domains[0] - self.n_bits))
        self.top = 1 << self.cap
        # per tree: the constants', the three stages', then the folds'
        self.tree_domains = self.domains[:1] * 4 + self.domains[1:]
        self.tree_widths = c["widths"] + [3 << k for k in self.folds]
        self.levels = [d - self.cap for d in self.tree_domains]  # path lengths
        # the committed columns in the order of their first opening, which is their power of vf2, and where each is opened
        self.columns: dict = {}
        for tree, col, dim, point in c["evals"]:
            self.columns.setdefault((tree, col, dim), []).append(point)


def split(data: bytes, shape: Shape) -> dict:
    """A proof file as ZisK saves it -- kind, publics, flat proof, 80 bytes of trailer -- cut into named parts. Tree 0
    is the constants', 1 to 3 the stages', 4 on the folds'."""
    pos = 0

    def take(n: int) -> bytes:
        nonlocal pos
        out = data[pos:pos + n]
        pos += n
        if len(out) != n:
            raise VerifyError("proof too short")
        return out

    def tree(i: int) -> dict:
        rows = [take(8 * shape.tree_widths[i]) for _ in range(shape.queries)]
        return {"rows": rows, "paths": [take(32 * shape.levels[i]) for _ in range(shape.queries)],
                "top": take(32 * shape.top)}

    kind, n_publics = words(take(16))
    if kind != 1 or n_publics != shape.publics:
        raise VerifyError("not a last proof of this circuit")
    out: dict = {"publics": take(8 * n_publics), "roots": [take(32) for _ in range(3)],
                 "evals": take(24 * shape.n_evals)}
    out["trees"] = [tree(i) for i in range(4)]
    out["roots"] += [take(32) for _ in shape.folds]
    out["trees"] += [tree(i) for i in range(4, 7)]
    out["final"], out["nonce"] = take(24 * shape.final), take(8)
    if len(data) - pos != 80:
        raise VerifyError("proof has the wrong length")
    return out


def top_root(top: bytes) -> bytes:
    level = [top[i:i + 32] for i in range(0, len(top), 32)]
    while len(level) > 1:
        level = [sha(level[i] + level[i + 1]) for i in range(0, len(level), 2)]
    return level[0]


class Transcript:
    """SHA-256 of everything absorbed. Output chunk 0 is the digest and chunk j its hash with j; a challenge is the
    next 24 bytes. Absorbing starts the output again."""

    def __init__(self, stream: bytes = b"") -> None:
        self.stream, self.offset = stream, 0

    def put(self, data: bytes) -> None:
        self.stream, self.offset = self.stream + data, 0

    def output(self, n: int) -> bytes:
        d = sha(self.stream)
        start, self.offset = self.offset, self.offset + n
        chunks = [d] + [sha(d + struct.pack("<I", j)) for j in range(1, (self.offset + 31) // 32)]
        return b"".join(chunks)[start:self.offset]

    def challenge(self) -> bytes:
        return self.output(24)


def constraint(c: dict, challenges: list, evals: list, publics: list) -> tuple:
    """The constraints' random combination at the opening point, before the division by the zerofier."""
    tmp: dict = {}
    values = {"tmp": tmp, "eval": evals, "challenge": challenges, "public": [gl.e(x) for x in publics]}

    def operand(kind: str, i: int) -> tuple:
        return gl.e(i) if kind == "number" else values[kind][i]

    for op, dest, a, b in c["constraints"]:
        tmp[dest] = {"add": gl.add, "sub": gl.sub, "mul": gl.mul}[op](operand(*a), operand(*b))
    return tmp[dest]


def replay(shape: Shape, proof: dict, roots: list[bytes]) -> tuple[list, list, bytes, list[int]]:
    """The transcript: the six challenges before folding, the folds', the proof of work's input, the positions."""
    t = Transcript(roots[0] + sha(proof["publics"]) + roots[1])
    alpha, gamma = t.challenge(), t.challenge()
    t.put(roots[2])
    vc = t.challenge()
    t.put(roots[3])
    xi = t.challenge()
    t.put(sha(proof["evals"]))
    vf1, vf2 = t.challenge(), t.challenge()
    folds = []
    for root in roots[4:]:
        t.put(root)
        folds.append(exts(t.challenge())[0])
    t.put(sha(proof["final"]))
    seed = t.challenge() + proof["nonce"]
    drawn = words(Transcript(seed).output(8 * -(-shape.queries * shape.domains[0] // QUERY_BITS_PER_WORD)))
    drawn_bits = sum((x & (1 << QUERY_BITS_PER_WORD) - 1) << (QUERY_BITS_PER_WORD * i) for i, x in enumerate(drawn))
    positions = [drawn_bits >> (shape.domains[0] * q) & ((1 << shape.domains[0]) - 1) for q in range(shape.queries)]
    return [exts(b)[0] for b in (alpha, gamma, vc, xi, vf1, vf2)], folds, seed, positions


def verify(c: dict, data: bytes) -> None:
    """Raises VerifyError unless `data` holds a valid proof."""
    shape = Shape(c)
    proof = split(data, shape)
    publics = words(proof["publics"])
    if any(x >= P for x in publics):
        raise VerifyError("public value out of range")
    trees = proof["trees"]
    roots = [top_root(t["top"]) for t in trees]
    if roots[0] != to_bytes(c["verkey"]):
        raise VerifyError("verification key")
    if roots[1:] != proof["roots"]:
        raise VerifyError("tree top")
    challenges, folds, seed, positions = replay(shape, proof, roots)
    if words(sha(seed + bytes(32)))[0] >> (64 - shape.pow_bits):
        raise VerifyError("proof of work")

    # constraints at xi
    xi, vf1, vf2 = challenges[3:]
    if xi[1:] == (0, 0):
        raise VerifyError("opening point in the base field")
    evals = exts(proof["evals"])
    xn = gl.power(xi, 1 << shape.n_bits)
    quotient = gl.horner([evals[i] for i in c["quotient"]], xn)
    if constraint(c, challenges, evals, publics) != gl.mul(quotient, gl.sub(xn, gl.ONE)):
        raise VerifyError("constraint")

    # f_0's batching: a column's weight is a power of vf2 by its first appearance among the openings
    order = list(shape.columns)
    opened: list[list] = [[] for _ in shape.points]
    for i, (tree, col, dim, point) in enumerate(c["evals"]):
        opened[point].append((tree, col, dim, gl.power(vf2, order.index((tree, col, dim))), evals[i]))
    wn = gl.w(shape.n_bits)
    zeros = [gl.scale(xi, pow(wn, p, P)) for p in shape.points]

    final = exts(proof["final"])
    for q, pos in enumerate(positions):
        for i, tr in enumerate(trees):
            row, path = tr["rows"][q], tr["paths"][q]
            idx = pos % (1 << shape.tree_domains[i])
            cur = sha(row)
            for k in range(len(path) // 32):
                sibling = path[32 * k:32 * k + 32]
                cur = sha(sibling + cur) if idx & 1 else sha(cur + sibling)
                idx >>= 1
            if cur != tr["top"][32 * idx:32 * idx + 32]:
                raise VerifyError(f"merkle {i}")
        x = gl.SHIFT * pow(gl.w(shape.domains[0]), pos, P) % P
        rows = [[v % P for v in words(tr["rows"][q])] for tr in trees[:4]]
        goal = gl.ZERO
        for zero, cols in zip(zeros, opened):
            num = gl.ZERO
            for tree, col, dim, weight, value in cols:
                v = tuple(rows[tree][col:col + 3]) if dim == 3 else gl.e(rows[tree][col])
                num = gl.add(num, gl.mul(gl.sub(v, value), weight))
            goal = gl.add(gl.mul(goal, vf1), gl.mul(num, gl.inv(gl.sub(gl.e(x), zero))))
        for r, k in enumerate(shape.folds):
            n, idx = 1 << k, pos & ((1 << shape.domains[r + 1]) - 1)
            row = trees[4 + r]["rows"][q]
            coset, at = exts(row), (pos & ((1 << shape.domains[r]) - 1)) >> shape.domains[r + 1]
            if (tuple(words(row[24 * at:24 * at + 24])) if r else coset[at]) != goal:
                raise VerifyError(f"fold {r}")
            # the coset's polynomial at the fold's challenge over the coset's first point
            first = pow(gl.SHIFT, 1 << (shape.domains[0] - shape.domains[r]), P) * pow(gl.w(shape.domains[r]), idx, P)
            root = pow(gl.w(k), P - 2, P)
            coeffs = [gl.scale(tuple(sum(v[j] * pow(root, i * m, P) for m, v in enumerate(coset)) % P
                                     for j in range(3)), pow(n, P - 2, P)) for i in range(n)]
            goal = gl.horner(coeffs, gl.scale(folds[r], pow(first, P - 2, P)))
        last = pow(gl.w(shape.domains[-1]), pos & ((1 << shape.domains[-1]) - 1), P)
        if gl.horner(final, gl.e(last)) != goal:
            raise VerifyError("final")
