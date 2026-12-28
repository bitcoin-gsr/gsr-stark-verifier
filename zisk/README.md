# ZisK's last proof, verified in GSR Script

A Tapleaf 0xC2 script that verifies the last proof of [ZisK](https://github.com/0xPolygonHermez/zisk) v1.5.0-alpha
at ZisK's own 128 bits of proven soundness. ZisK is a zkVM over the Goldilocks field. Its last proof
(`vadcop_final_compressed`) covers the whole execution, and nothing verifies it recursively, so it can be shaped for
Script.

This is a prototype: unaudited, and built on an alpha release that its authors say is not for production.

`../wrapper/` replaces this last proof by two smaller steps and verifies the second in Script: 53,701 WU at 100
bits and 74,546 WU at 128, with a slower prover and a security argument that nobody outside has reviewed.

## Result

ZisK's Fibonacci example. The spend at rate 1/32 was mined on a regtest node with Tapleaf 0xC2 active; the one at
rate 1/64 ran through the same interpreter.

| | Rate 1/32 (the fixture) | Rate 1/64 |
|---|---:|---:|
| Spend | 294,663 WU | 266,853 WU |
| Witness items | 269,936 B | 242,352 B |
| Script | 22,808 B | 22,798 B |
| Varops, share of the spend's budget | 82% | 80% |
| Queries | 41 | 35 |
| Prover's time for this stage | 23 s | 70 s |

The witness has the same size for every program and every length of execution. The script holds the statement, the
proof's 68 public values, so its size depends on them: with all 68 nonzero the spend at rate 1/32 is 295,226 WU. A
proof of Fibonacci of 90 instead of 10 spends 294,680 WU.

Stock ZisK takes 25 to 26 s for this stage. The proof below it is unchanged; it took 8.6 minutes in the run used here.
Times are single runs on an Apple M4 Pro, CPU only.

Soundness by ZisK's own calculator, in the Johnson-bound regime that is proven: batching 128 bits, folding 138 or
more, queries 128 with 27 bits of proof of work. Digests are 32 bytes. There is no trusted setup.

## What differs from stock ZisK

Only the last stage. Its circuit still verifies the proof below it under BLAKE3.

- **Hash:** SHA-256 instead of BLAKE3, because it is an opcode.
- **Low-degree test:** FRI instead of STIR. STIR adds quotient and interpolation checks to every round after the
  first, which Script would pay for.
- **Paths:** each query has its own Merkle path up to a published level of 32 nodes, instead of one shared
  multiproof.
- **Final polynomial:** 256 coefficients.

`pil2-proofman-v1.5.0-alpha-sha256.patch` adds SHA-256 to pil2-proofman's C++ prover and verifier, and a setup command
that reshapes an existing last stage. `zisk-v1.5.0-alpha-sha256.patch` builds ZisK against that checkout and exposes
the command.

SHA-256 is used as follows, for a stream of field elements at 8 little-endian bytes each:

| | |
|---|---|
| Merkle leaf, Merkle node, commitment to the publics, the evaluations and the final polynomial | `D = SHA-256(stream)` |
| Transcript output, 32-byte chunk `j` | `D` for `j = 0`, `SHA-256(D ‖ le32(j))` after that |
| Proof of work | `SHA-256(challenge ‖ nonce ‖ 32 zero bytes)`, top 27 bits of its first word, unreduced, zero |

## The verifier

- `verifier/reference.py`: the verifier in Python, the specification of the script.
- `verifier/generate.py`: the script generator. The script is made for one circuit and one statement.
- `verifier/packed.py`, `verifier/field.py`: arithmetic. An element of the cubic extension is one integer with three
  160-bit lanes.
- `fixtures/circuit.json`: the circuit's geometry and constraints, extracted from ZisK's proving key.

Three things keep it small:

- What runs once per query is one macro, so its weight counts once for all 41 queries.
- The batched openings are checked without a division. `f_0(x)` is a sum of fractions, one for each of the 69
  opening points; the script adds them up as one numerator and one denominator and checks
  `f_0(x) * denominator = numerator`.
- The final polynomial is one integer with an element per coefficient. Folding its upper half onto its lower half eight
  times evaluates it.

The script hashes raw digests, while ZisK reduces each of their words modulo p first. The two disagree only if a word
of an honest digest is p or more, about once in 2^30 digests. The script then refuses, which happens to about one
honest proof in 230,000. The proof of work is different: a word of p or more reduces to less than 2^32 and passes ZisK's
check, so a prover that searched on reduced words would make the script refuse about one honest proof in 33. The
patch makes the prover's search compare the raw word, as the script does.

## Run it

`tools/build.sh` builds the node, the meter and the gsr CLI. Python 3.10 or newer, as for the main verifier.

```bash
python3 zisk/tools/run.py
```

```bash
python3 -m unittest discover -s zisk/tests -v
```

The tests give every tampered proof to the full script and to one with only the targeted check enabled, compare the
script's verdicts with the reference's, and change each of the 68 public values. They also run the packed arithmetic,
the xi check and the proof-of-work check on their own, at the bounds the generator relies on.

## Make a proof

This needs both repositories side by side at tag `v1.5.0-alpha` with the patches applied, Rust 1.96 or newer, and
ZisK's proving key at `$KEY/provingKey`. The setup command rewrites the last stage in place: to keep the stock key,
run it on a copy of the key folder whose `Zisk` and `vadcop_final` entries are links to the original.

In the ZisK checkout:

```bash
cargo build --release --features cpu-only
```

In `examples/fibonacci/guest`, with the tools from `target/release` on the path:

```bash
cargo-zisk prove --release -i samples/example-input.bin -k $KEY/provingKey -o final.bin
```

```bash
cargo-zisk-dev proofman-setup script-compressed-final -b $KEY --blowup 5
```

```bash
cargo-zisk wrap -p final.bin -k $KEY/provingKey --minimal -o last.bin
```

In this repository:

```bash
python3 zisk/tools/run.py --proof last.bin --stage $KEY/provingKey/zisk/vadcop_final_compressed
```

On a slow machine, raise `PROOFMAN_SETTLE_TIMEOUT_S` above its 600 s default. `tools/native.py` checks a proof with
pil2-proofman's C++ verifier, and `tools/extract.py` writes `fixtures/circuit.json`.

## Limits

- A bridge would take some public values from the witness instead of fixing all of them in the script.
- The hash family is one setting for the whole prover process while the last stage runs. That is safe because the
  stage runs alone; a production fork should carry it with each tree and transcript.
- CPU only. There is no CUDA path for SHA-256.
- The saved proof's hash tag still says BLAKE3, so `cargo-zisk verify` refuses it. Use `tools/native.py`.
- Fewer queries need a protocol change. By a model of ePrint 2026/2056 (not built), a fresh challenge for each
  batched column and each fold, instead of powers of one, would allow 39 queries at the same bits, about 11,900 WU
  less; sampling beyond the Johnson bound (BEEP) 37 or 38, about 15,500–17,600 WU less. Both change ZisK's prover.

## Review suggestions not taken

Two rounds of independent correctness and minimalism reviews ran on this verifier. The first found that the prover's
proof of work, which compared the reduced word, made the script refuse about 1 in 33 honest proofs. That and the other
findings of both rounds are fixed; the fixes after the second round were not reviewed again. These suggestions were left
out on purpose:

- Reduce `sha256_goldilocks.cpp`'s tree functions to a halving loop, since the arity is always 2. They mirror
  `blake3_goldilocks.cpp` line for line, which keeps the patch easy to review against ZisK's own code.
- Move `gsr()`, `compress()` and the regtest spend that `zisk/tools/run.py` shares with `tools/run.py` into
  `tools/node.py`. It saves about 15 lines but changes the main verifier's tool.
