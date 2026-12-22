# ZisK's last proof, verified in GSR Script

A Tapleaf 0xC2 script that verifies the last proof of [ZisK](https://github.com/0xPolygonHermez/zisk) v1.5.0-alpha, at ZisK's own 128 bits of proven soundness. ZisK is a zkVM over the Goldilocks field. Its last proof (`vadcop_final_compressed`) covers the whole execution, and nothing verifies it recursively, so it can be shaped for Script.

This is a prototype: unaudited, and built on an alpha release that its authors say is not for production.

## Result

ZisK's Fibonacci example. The spend at rate 1/32 was mined on a regtest node with Tapleaf 0xC2 active; the one at rate 1/64 ran through the same interpreter.

| | Rate 1/32 (the fixture) | Rate 1/64 |
|---|---:|---:|
| Spend | 296,978 WU | 269,168 WU |
| Witness items | 269,936 B | 242,352 B |
| Script | 25,123 B | 25,113 B |
| Varops, share of the spend's budget | 88% | 85% |
| Queries | 41 | 35 |
| Prover's time for this stage | 23 s | 70 s |

The witness has the same size for every program and every length of execution. Stock ZisK takes 25 s for this stage. The proof below it is unchanged; it took 8.6 minutes in the run used here. Times are single runs on an Apple M4 Pro, CPU only.

Soundness by ZisK's own calculator, in the Johnson-bound regime that is proven: batching 128 bits, folding 138 or more, queries 128 with 27 bits of proof of work. Digests are 32 bytes. There is no trusted setup.

## What differs from stock ZisK

Only the last stage. Its circuit still verifies the proof below it under BLAKE3.

- **Hash:** SHA-256 instead of BLAKE3, because it is an opcode.
- **Low-degree test:** FRI instead of STIR. STIR needs quotients and interpolation hints that FRI does without, and I estimated its witness at about the same size.
- **Paths:** each query has its own Merkle path up to a published level of 32 nodes, instead of one shared multiproof.
- **Final polynomial:** 256 coefficients.

`pil2-proofman-v1.5.0-alpha-sha256.patch` adds the SHA-256 family to the prover (C++) and the verifiers, and a setup command that reshapes an existing last stage. `zisk-v1.5.0-alpha-sha256.patch` builds ZisK against that checkout and exposes the command.

SHA-256 is used as follows, for a stream of field elements at 8 little-endian bytes each:

| | |
|---|---|
| Merkle leaf, Merkle node, commitment to the publics, the evaluations and the final polynomial | `D = SHA-256(stream)` |
| Transcript output, 32-byte chunk `j` | `D` for `j = 0`, `SHA-256(D ‖ le32(j))` after that |
| Proof of work | `SHA-256(challenge ‖ nonce ‖ 32 zero bytes)`, top 27 bits of its first word zero |

## The verifier

- `verifier/reference.py`: the verifier in Python, the specification of the script.
- `verifier/generate.py`: the script generator. The script is made for one circuit and for one statement, the proof's 68 public values.
- `verifier/packed.py`, `verifier/field.py`: arithmetic. An element of the cubic extension is one integer with three 160-bit lanes.
- `fixtures/circuit.json`: the circuit's geometry and constraints, extracted from ZisK's proving key.

Three things keep it small:

- What runs once per query is one macro, so its weight counts once for all 41 queries.
- The batched openings are checked without a division. With `d_o = x - xi * w^o` over the 69 opening points and `Z` their product, the script checks `f_0(x) * Z = sum over o of vf1^(68 - o) * (Z / d_o) * (columns - evaluations)`, and gets every `Z / d_o` from running products.
- The final polynomial is one integer with a lane per coefficient. Folding its upper half onto its lower half eight times evaluates it.

The script hashes raw digests, while ZisK reduces each of their words modulo p first. The two disagree only if a word of an honest digest is p or more, about once in 2^30 digests. The script then refuses, which happens to about one honest proof in 2^17.

## Run it

`tools/build.sh` builds the node, the meter and the gsr CLI.

```bash
python3 zisk/tools/run.py
```

```bash
python3 -m unittest discover -s zisk/tests -v
```

The tests give every tampered proof to the full script and to one with only the targeted check enabled, compare the script's verdicts with the reference's, and change each of the 68 public values.

## Make a proof

This needs both repositories side by side at tag `v1.5.0-alpha` with the patches applied, Rust 1.96 or newer, and ZisK's proving key at `$KEY/provingKey`.

```bash
cargo build --release --features cpu-only
```

```bash
cargo-zisk prove --release -i samples/example-input.bin -k $KEY/provingKey -o final.bin
```

```bash
cargo-zisk-dev proofman-setup script-compressed-final -b $KEY --blowup 5
```

```bash
cargo-zisk wrap -p final.bin -k $KEY/provingKey --minimal -o last.bin
```

```bash
python3 zisk/tools/run.py --proof last.bin --stage $KEY/provingKey/zisk/vadcop_final_compressed
```

The setup command rewrites the last stage in place. To keep the stock key, run it on a copy of the key folder whose `Zisk` and `vadcop_final` entries are links to the original. On a slow machine, raise `PROOFMAN_SETTLE_TIMEOUT_S` above its 600 s default.

`tools/native.py` checks the same proof with pil2-proofman's C++ verifier, and `tools/extract.py` writes `fixtures/circuit.json`.

## Limits

- A bridge would take some public values from the witness instead of fixing all of them in the script.
- The hash family is one setting for the whole prover process while the last stage runs. That is safe because the stage runs alone; a production fork should carry it with each tree and transcript.
- CPU only. There is no CUDA path for SHA-256.
- The saved proof's hash tag still says BLAKE3, so `cargo-zisk verify` refuses it. Use `tools/native.py`.
