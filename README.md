# A STARK verifier in GSR Bitcoin Script

This repository verifies one RISC Zero STARK proof inside one Bitcoin transaction. The proof is a RISC Zero v3.0.6
succinct receipt. The verifier is a Tapleaf 0xC2 script, which runs under the Great Script Restoration (GSR)
proposals: the BIP 440 varops budget, the opcodes BIP 441 restores, and the reusable-macros draft. The spend weighs
**321,376 WU**, uses **1,829,034,486 varops** of its 3,213,260,000 budget, is accepted under standard policy and is
mined on regtest.

> **Warning: research code. Do not use it in production.**
>
> This is an experimental research artifact. It has not been audited or independently reviewed for
> cryptographic or implementation security. It targets proposed consensus changes (Tapleaf 0xC2) that are not
> part of Bitcoin. The verifier is fixed-shape: it checks one pinned proof statement, with hard-coded circuit
> commitments, FRI parameters and public inputs, not arbitrary STARK proofs. Use it at your own risk; see
> [`LICENSE`](LICENSE) for the disclaimer of warranty and liability.

The code is extracted from [zkpinbtc/gsr-stark-verifier](https://github.com/zkpinbtc/gsr-stark-verifier)
(`risc0-succinct/`, upstream `a10f734`). The generated script is byte-identical to that repository's.

## Measurements

The complete transaction (one input, one output) was metered by Core's interpreter and then funded, accepted with
`testmempoolaccept` and mined on activated regtest. The node is
[bitcoin-gsr/bitcoin](https://github.com/bitcoin-gsr/bitcoin) branch `gsr` at `de567461d0`.

| | plain | `gsr compress` (default) | `gsr anchor` + `gsr compress` |
|---|---:|---:|---:|
| Script | 160,600 B | 91,550 B | 77,321 B |
| Witness | 762 items, 227,724 B | same | same |
| Transaction weight | 390,426 WU | **321,376 WU** | 307,147 WU |
| Varops used / budget | 1,767,185,586 / 3,903,760,000 (45%) | **1,829,034,486** / 3,213,260,000 (57%) | 1,851,413,658 / 3,070,970,000 (60%) |
| Unrolled script (limit 4,000,000 B) | 3,361,215 B | 3,361,215 B | 3,378,159 B |
| Macro references visited | 15,553 | 156,744 | 139,599 |
| Peak stack + altstack entries (limit 32,768) | 2,652 | 2,652 | 2,652 |
| Peak stack + altstack bytes | 334,152 | 334,152 | 334,152 |
| Largest element | 16,384 B | 16,384 B | 16,384 B |
| SHA-256 calls | 4,712 | 4,712 | 4,712 |

All three fit the 400,000 WU standard limit. The varops budget is 10,000 × weight minus 500,000 for the leaf's
commitment check, so a smaller script also gets a smaller budget. Compression moves repeated instruction
sequences into macros. It costs varops (each macro reference visited is charged while unrolling) but saves weight.
`gsr compress` alone unrolls to exactly the generated script, so it is the default. `gsr anchor` first
rewrites deep stack reads to count from the stack bottom, which makes them repeat. It saves another 14,229 WU, but
the script that runs is no longer the generated one byte for byte, and anchoring takes several minutes. The machine-readable
reports are in [`reports/`](reports/).

The 762 witness items are 12 setup items and 15 items for each of the 50 queries. Together they hold the
222,668-byte seal, 4,800 bytes of DEEP quotient hints and the 256-byte control-ID inclusion path. The source repository measured 388,398 WU on the
older `gsr-full` node (`d279905`). The plain script here is 2 kB larger because the `gsr` branch has no `OP_MULTI`.

## What is verified

The script runs RISC Zero's `SuccinctReceipt::verify_integrity` for one statement:

- **Transcript.** Fiat–Shamir runs over padded SHA-256 (`ShaRng` with `OP_SHA256`). It is seeded with the proof
  system and circuit info. Every seal word is range-checked to be below the BabyBear prime.
- **Statement.** The output globals must carry the inner control root and the claim digest. `po2` must be 18.
  The code commitment must equal the control ID, and the control ID's inclusion path must lead to the control root.
- **Constraints.** The recursion circuit's constraint program (`poly_ext`, 12,359 steps, compiled into straight-line
  Script) is evaluated at the out-of-domain point. Mixed with `poly_mix`, it must equal the check polynomial times
  the vanishing factor.
- **50 FRI queries.** Query positions come from the transcript. Each query checks four trace rows and three FRI
  layers against their Merkle commitments, combines the rows into the DEEP-ALI value, folds three rounds by 16, and
  evaluates the degree-64 final polynomial.
- **Exact consumption.** Every witness item has a fixed size. The script ends with exactly one `1` on the stack.

**Hard-coded:** the recursion circuit (`RECURSION:rev1v1`, its 643 taps and constraint program from
`fixtures/circuit.json`), `po2` 18, the FRI parameters (50 queries, inverse rate 4, fold 16, final degree 64),
the `sha-256-padded` hash suite, and the statement: control ID, control root, inner control root and claim digest.
The claim digest commits to the guest's image ID, its journal, successful exit and no assumptions. Proving another
statement needs a regenerated script. Conjectured security is about 97 bits, as in stock RISC Zero.

**Witness:** the seal, the control-ID inclusion path and index, and one DEEP quotient hint per query and tap
combination.

The fixture is a receipt of RISC Zero's `multi_test` guest running a 64k-cycle busy loop, with an empty journal.
Its last recursion layer is re-proved with the identity program under `sha-256-padded`. This suite is RISC Zero's
SHA-256 suite with FIPS 180-4 padding, so every Merkle and transcript digest is a plain `SHA256(preimage)` that
`OP_SHA256` can recompute. Stock RISC Zero hashes with the bare compression function, which Script cannot reproduce.

## How the script works

[`verifier/generate.py`](verifier/generate.py) emits the script, and a symbolic stack model in
[`verifier/script.py`](verifier/script.py) computes every `PICK` and `ROLL` depth. Reading these two files in order
gives the whole verifier:

1. **Setup** (`Gen.generate`). It replays the transcript: it absorbs the output globals and the four trace
   commitments, then draws the mix values, `poly_mix` and the out-of-domain point `z`. It checks the control-ID
   path and evaluates the constraint program. It then precomputes everything the queries share: powers of the FRI
   mix, combined coefficients, DEEP denominators, FRI round mixes and the final polynomial. It moves these values
   through the altstack into one fixed block.
2. **Queries** (`Gen.query_body`). The 11,732-byte query body is declared once as a macro. It is called 50 times,
   once per query position taken from the transcript. Each call consumes its 15 witness items.
3. **Field arithmetic** ([`verifier/field.py`](verifier/field.py), [`verifier/packed.py`](verifier/packed.py)).
   A BabyBear⁴ element is one integer with four 96-bit lanes, so an extension multiplication is one `OP_MUL`
   followed by a lane-wise reduction. The generator tracks an upper bound for every value. It inserts a reduction
   only where a bound would overflow, and it fails if any reduction would run outside its proven range.
4. **No inversions.** For each query and tap combination, the prover supplies the DEEP quotient `q`. The script
   checks `q · D(x) = tot(x) − U(x)` and range-checks `q`. A wrong hint fails, so the hints need no trust.

The generator makes two passes. The first counts how often each value is read. The second turns each value's last
read into a `ROLL` and pushes recurring large constants only once. Without these two passes, the plain script
would weigh 456,570 WU and peak at 17,564 stack entries.

[`verifier/reference.py`](verifier/reference.py) is a pure-Python port of RISC Zero's verifier. It is the
specification the generator follows, and it computes the DEEP hints.

### Opcodes beyond BIP 440/441

The verifier needs one feature beyond BIP 440 and BIP 441: **reusable macros** (`OP_MACRO` 0xd0 declarations and
`OP_CALLMACRO` 0xd1 references, from the GSR reusable-macros draft). The plain script declares 14 macros: the query
body, and field routines for extension multiplication, canonical form, lane spreading and Barrett reduction at
several widths. Unrolled, the script is 3.36 MB, 21 times its committed size, so it cannot fit in a standard
transaction without macros. The script uses none of the other opcodes on the `gsr` branch: no `OP_TX`,
`OP_CHECKSIGFROMSTACK`, `OP_TWEAKADD` or `OP_BYTEREV`.

The executed opcodes are `CAT`, `SUBSTR`, `LEFT`, `AND`, `OR`, `XOR`, `MUL`, `MOD`, `LSHIFT`, `RSHIFT` and `2DIV`,
which BIP 441 restores, plus `ADD`, `SUB`, `SHA256`, `SIZE`, `EQUAL`, `NUMEQUAL`, `VERIFY`, `IF`/`ENDIF`, the stack
ops, and `DEPTH` in the anchored variant.

## Reproduce

You need Python 3.10 or newer (standard library only), git, CMake, Boost headers, a C++20 compiler and Rust
(`cargo`). On macOS: `brew install cmake boost`.

```bash
tools/build.sh
```

This builds the pinned node (`bitcoind`, `bitcoin-cli`, `bitcoin-util`), the stack meter and the `gsr` CLI from
[bitcoin-gsr/gsr-tooling](https://github.com/bitcoin-gsr/gsr-tooling) at `6bafd3b`, all into `build/`. Set
`GSR_NODE_REPO` or `GSR_TOOLING_REPO` to clone from a local mirror.

```bash
python3 tools/run.py
```

This generates the script and witness, compresses the script with `gsr compress`, and checks that it unrolls
unchanged. It checks the script with `gsr check`, meters the complete spend, starts a throwaway regtest node with
Tapleaf 0xC2 active, and funds, accepts and mines the spend. Add `--plain` to skip compression, `--anchor` to add
`gsr anchor`, or `--no-regtest` to only meter. The report goes to `build/report.json`.

```bash
python3 -m unittest discover -s tests -v
```

The tests take a few seconds. The valid receipt must pass under `bitcoin-util evalscript` with its exact budget,
and fail with one varop less. These tampered receipts must be rejected by both the reference verifier and the
script:

- ten single-word seal changes: output globals, `po2`, the code commitment, the out-of-domain coefficients, an FRI
  commitment, the final polynomial, a trace row, a Merkle path, an FRI path, and a non-canonical field encoding;
- a different claim digest or control root.

The script must also reject a flipped DEEP hint and a missing, extra or truncated witness item. Every case runs
against the plain script and, after `tools/run.py`, also against the compressed one.

The meter ([`tools/meter.cpp`](tools/meter.cpp)) exists only because Core does not report stack peaks. It compiles
the node's own `interpreter.cpp` with two observational hooks: one counts `OP_SHA256`, one records peaks before
Core's size check. Its weight, budget and varops match `bitcoin-util evalscript` and `decoderawtransaction`.

### Regenerating the fixture

The pinned receipt was produced by the source repository's patch to RISC Zero v3.0.6.
[`prover/risc0-v3.0.6.patch`](prover/risc0-v3.0.6.patch) is that patch cut down to what the fixture needs. It adds
the `sha-256-padded` hash suite and an ignored test, `gsr_fixture`, that proves the busy loop, re-proves it under
the padded suite, verifies it natively and writes `receipt.json` and `seal.bin`. It also adds a `RISC0_SKIP_METAL`
switch to skip Metal kernels on hosts without Apple's Metal toolchain; local builds here need it. The guest needs
the RISC Zero toolchain (`rzup`). The build takes about 12 minutes and the proof about a minute.

A regenerated receipt has the same control ID, control root, inner control root, post state and witness item
sizes. The guest's image ID (`claim.pre`) depends on how the guest ELF was built, so the claim digest and the seal
can differ from the pinned ones. The generator reads the statement from `receipt.json`, so the runner and tests
work on a regenerated fixture unchanged. A receipt regenerated here with toolchain 1.97.0 had a different image ID.
It passed the reference verifier and the plain script, at the same 390,426 WU.

```bash
git clone https://github.com/risc0/risc0 && cd risc0 && git checkout 1cc70cf05033a79ebc90f07c679cb4bd1cd301b9
```

```bash
git apply ../gsr-stark-verifier-poc/prover/risc0-v3.0.6.patch
```

```bash
RISC0_SKIP_METAL=1 GSR_FIXTURE_DIR=$PWD/../gsr-stark-verifier-poc/fixtures cargo test --release -p risc0-zkvm --features prove --lib gsr_fixture -- --ignored --nocapture
```

`fixtures/circuit.json` comes from RISC Zero's generated circuit sources: run
`python3 tools/extract_circuit.py <risc0 checkout>`.

## Layout

```
fixtures/   receipt.json, seal.bin (the pinned receipt); circuit.json (recursion circuit taps and constraints)
verifier/   generate.py (script + witness), script.py (assembler), field.py, packed.py, babybear.py,
            reference.py (Python verifier), witness.py (seal split, DEEP hints)
tools/      build.sh, run.py, node.py (Taproot spend, evalscript, regtest), meter.cpp, build_meter.py,
            extract_circuit.py
tests/      test_verifier.py
prover/     risc0-v3.0.6.patch
reports/    measured runs: plain.json, compress.json, anchor.json
```

## What was cut from the source repository, and why

The goal was to keep only the verifier, so a reader can follow it in one sitting.

- **Base version.** This repository uses the stock-parameter generator from upstream `risc0-succinct/`. Smaller
  variants exist. The rollup verifier (`verifier.py` and `verifier_leaf.py`, 172,059 WU for a settlement) and the
  parametrized generator it uses reach about 169,000 WU for the verifier alone. They get there with different FRI
  parameters: 18 queries, blowup 16, 28-bit grinding and 26-byte truncated digests. That needs an 883-line patch to
  RISC Zero with process-wide FRI parameters, a grinding search and a nonstandard hash suite, and the rollup
  version is also bound to the bridge's journal format. The script's structure is the same in all of them, and
  the savings come from the parameters. The stock version verifies a receipt from RISC Zero's unmodified
  recursion circuit with only the hash suite changed, which is the clearer starting point.
- **Covenant mode and the privacy rollup.** `covenant.py`, the `OP_TX` claim binding, the covenant fixture and
  everything under `privacy-rollup/` are not part of verifying a proof.
- **Recursive Stwo.** This second verifier is a separate Rust workspace with its own fixtures, vendored crates and
  lowering. It does not separate cleanly.
- **Native differential test.** `differential.py` ran RISC Zero's native verifier on 34 negative cases and compared
  264 intermediate values. It needs a patched RISC Zero build. Here the reference verifier and the script are
  cross-checked; the native comparison stays in the source repository's `reports/differential.txt`.
- **Repo-local compressor.** `compress.py`, `check_compression.py` and `compare_deflate.py` are replaced by
  gsr-tooling's `gsr compress`, `gsr unroll` and `gsr check`.
- **Meter and transaction tooling.** The C++ meter and its stage snapshots and opcode histograms are reduced to
  stack peaks and SHA-256 counts. Core's Python functional-test framework is replaced by about 100 lines of
  standard-library Taproot code. The `bitcoin` submodule is replaced by a pinned commit in `tools/build.sh`.
- **RISC Zero patch.** The patch went from 1,323 lines to 372. It keeps the padded suite and one fixture test, and
  adds the `RISC0_SKIP_METAL` switch. It drops the trace instrumentation, operation counters, covenant guest,
  native-oracle test and the `identity_sha256_padded` host API.
- **Research notes** (`gsr-opcodes.md`, `next-verifiers.md`, sizing and measurement notes) are not needed to run or
  read the verifier.

## License

MIT, as in the source repository; see [`LICENSE`](LICENSE). The file the RISC Zero patch adds
(`sha_padded.rs`) carries RISC Zero's Apache-2.0 header, as in the source repository's patch.
