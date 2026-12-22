# ZisK's last proof under SHA-256

A prototype: [ZisK](https://github.com/0xPolygonHermez/zisk) v1.5.0-alpha produces its compressed last proof (`vadcop_final_compressed`) with SHA-256 instead of BLAKE3, so that a GSR Script, where SHA-256 is an opcode, can verify it. There is no Script verifier for it yet.

Only the last proof changes. Its circuit still verifies the proof below it under BLAKE3, and nothing verifies the last proof except the final verifier, so no circuit has to know SHA-256. The soundness analysis is the same: it treats the hash as a random oracle either way.

## What the patches do

- `pil2-proofman-v1.5.0-alpha-sha256.patch` adds a `sha256` hash family to the prover (C++) and the verifier (Rust), a `hashFamily` field that a stage's `starkinfo.json` can carry, and a setup command that gives an existing last stage that family.
- `zisk-v1.5.0-alpha-sha256.patch` builds ZisK against that checkout, exposes the setup command, and adds a verifier entry point and a test.

The hash, for a stream of Goldilocks words:

| | |
|---|---|
| Digest of a stream | `D = SHA-256(the words, 8 bytes each, little-endian, reduced below p)` |
| Merkle leaf, Merkle node (two children, 8 words), `hash(p)` commitments | `D`, as four words |
| Proof of work | `D` of `[c0, c1, c2, nonce, 0, 0, 0, 0]`, first word below `2^(64 - bits)` |
| Transcript output, 32-byte chunk `j` | `D` for `j = 0`, `SHA-256(D ‖ le32(j))` after that |

A 32-byte chunk is read as four little-endian words, each reduced below p by one subtraction. A read after a `put` starts again at chunk 0 of the longer stream.

## Result

Measured on an Apple M4 Pro (14 cores, 48 GB, CPU only) with ZisK's Fibonacci example.

| | BLAKE3 (stock) | SHA-256 |
|---|---:|---:|
| Last proof | 250,456 B | 250,776 B |
| Time for the last stage | 25 to 26 s | 26 to 27 s |
| Stage verification key | `[14632057591862662816, …]` | `[9418177733661615440, …]` |

Both proofs are Merkle multiproofs, so their sizes differ only by how the query paths overlap. The proof below the last stage is the same in both cases; it took 8.6 minutes in the run used here.

The SHA-256 proof verifies with the Rust verifier over SHA-256 types. It is refused under BLAKE3, with any of four words flipped, and under another key. The BLAKE3 proof made by the patched build still verifies with the stock `cargo-zisk verify`.

## Reproduce

With both repositories checked out side by side at tag `v1.5.0-alpha`, the patches applied, and ZisK's proving key at `$KEY/provingKey`:

```bash
cargo build --release --features cpu-only
```

```bash
cargo-zisk prove --release -i samples/example-input.bin -k $KEY/provingKey -o final.bin
```

```bash
cargo-zisk-dev proofman-setup rehash-compressed-final -b $KEY
```

```bash
cargo-zisk wrap -p final.bin -k $KEY/provingKey --minimal -o last-sha256.bin
```

```bash
ZISK_SHA256_PROOF=last-sha256.bin ZISK_SHA256_VK=$KEY/provingKey/zisk/vadcop_final_compressed/vadcop_final_compressed.verkey.json cargo test --release -p zisk-verifier --test sha256_last_proof
```

`rehash-compressed-final` rewrites the last stage's `starkinfo.json` and verification key in place and removes its constant tree, which the prover rebuilds. To keep the BLAKE3 key, run it on a copy of the key folder whose `Zisk` and `vadcop_final` entries are links to the original. ZisK needs Rust 1.96 or newer, and on a slow machine `PROOFMAN_SETTLE_TIMEOUT_S` raised above its 600 s default.

## Limits

- The stage's family is one setting for the whole process while that stage runs. That is safe here because the last stage runs alone; a production fork should carry the family with each tree and transcript.
- CPU only. There is no CUDA SHA-256 path.
- The saved proof's hash tag still says BLAKE3 and `cargo-zisk verify` does not know the family, so the SHA-256 proof is checked by the test above.
- The parameters are ZisK's: 2^18 rows at rate 1/32, STIR with 41, 26 and 22 queries and 27, 26 and 23 bits of proof of work, 32-byte digests, multiproof paths. A Script verifier would want its own paths and tree tops, and probably FRI.
- Digest words are reduced below p before they are hashed again. A Script that hashes raw 32-byte digests computes a different parent whenever a word of a digest is p or more, about once in 2^30 digests.
- The transcript hashes its whole stream again for each challenge. A Script would prefer a chained state.
- Not reviewed, and built on an alpha release that its authors say is not for production.
