# A STARK verifier in GSR Bitcoin Script

This repository verifies one RISC Zero STARK proof inside one Bitcoin transaction. The proof is a RISC Zero v3.0.6
succinct receipt whose last recursion layer is re-proved with [parameters chosen for a small proof](#proof-parameters):
20 FRI queries at rate 1/16, 28 bits of proof of work and 26-byte digests. The verifier is a Tapleaf 0xC2 script,
which runs under the Great Script Restoration (GSR) proposals: the BIP 440 varops budget, the opcodes BIP 441
restores, and the reusable-macros draft. The spend weighs **150,424 WU**, uses **995,928,912 varops** of its
1,503,740,000 budget, is accepted under standard policy and is mined on regtest. With RISC Zero's own parameters
the same verifier's spend weighs 281,308 WU (`main`, commit `48bf0d9`).

> **Warning: research code. Do not use it in production.**
>
> This is an experimental research artifact. It has not been audited or independently reviewed for
> cryptographic or implementation security. It targets proposed consensus changes (Tapleaf 0xC2) that are not
> part of Bitcoin. The verifier is fixed-shape: it checks one pinned proof statement, with hard-coded circuit
> commitments, FRI parameters and public inputs, not arbitrary STARK proofs. Its proof parameters are not RISC
> Zero's; [Proof parameters](#proof-parameters) gives their soundness. Use it at your own risk; see
> [`LICENSE`](LICENSE) for the disclaimer of warranty and liability.

The code is extracted from [zkpinbtc/gsr-stark-verifier](https://github.com/zkpinbtc/gsr-stark-verifier)
(`risc0-succinct/`, upstream `a10f734`). [Changes to the generator](#changes-to-the-generator) lists where the
script now differs from that repository's.

## Measurements

The complete transaction (one input, one output) was metered by Core's interpreter and then funded, accepted with
`testmempoolaccept` and mined on activated regtest. The node is
[bitcoin-gsr/bitcoin](https://github.com/bitcoin-gsr/bitcoin) branch `gsr` at `de567461d0`.

| | plain | `gsr compress` (default) |
|---|---:|---:|
| Script | 110,158 B | 51,658 B |
| Witness | 313 items, 97,777 B | same |
| Transaction weight | 208,926 WU | **150,424 WU** |
| Varops used / budget | 961,473,312 / 2,088,760,000 (46%) | **995,928,912** / 1,503,740,000 (66%) |
| Unrolled script (limit 4,000,000 B) | 2,287,408 B | 2,287,408 B |
| Macro references visited | 15,538 | 88,278 |
| Peak stack + altstack entries (limit 32,768) | 1,804 | 1,804 |
| Peak stack + altstack bytes | 255,741 | 255,741 |
| Largest element | 16,384 B | 16,384 B |
| SHA-256 calls | 2,346 | 2,346 |

Both fit the 400,000 WU standard limit. The varops budget is 10,000 × weight minus 500,000 for the leaf's
commitment check, so a smaller script also gets a smaller budget. `gsr compress` moves repeated instruction
sequences into macros and unrolls to exactly the generated script. It saves weight but costs varops: unrolling is
charged for every macro reference and every instruction it substitutes, plus the bytes it writes. The
machine-readable reports are in [`reports/`](reports/).

The 313 witness items are 13 setup items and 15 items for each of the 20 queries.

## Proof parameters

RISC Zero proves a guest in layers: segment proofs, then lift and join proofs of the recursion circuit, then one
last recursion proof that the verifier checks. Only that last proof has other parameters here. The proofs below
it, the recursion circuit and the inner control root are RISC Zero's.

| | RISC Zero v3.0.6 (`main`, `48bf0d9`) | this branch |
|---|---:|---:|
| FRI queries | 50 | 20 |
| Code rate | 1/4 | 1/16 |
| Proof of work before the queries | none | 28 bits |
| Commitment digests | 32 B | 26 B |
| Top layer of every Merkle tree | 32 nodes | 32 nodes |
| Soundness, proven | 46.8 bits | 55.2 bits |
| Soundness, conjectured (proximity gaps) | 78.9 bits | 76.6 bits |
| Soundness, conjectured (toy problem) | 99.8 bits | 102.4 bits |
| Seal | 222,668 B | 109,352 B |
| Witness | 762 items, 227,725 B | 313 items, 97,777 B |
| Script, compressed | 51,483 B | 51,658 B |
| Spend | 281,308 WU | **150,424 WU** |
| Varops | 1,553,766,101 | 995,928,912 |

**Why these.** The queries were 91% of RISC Zero's seal, so the parameters are chosen to need fewer of them. A
query here costs 4,002 witness bytes: 2,470 of Merkle paths, 720 of FRI rows, 716 of trace rows and 96 of DEEP
hints. At rate 1/16 a query counts for 4 conjectured bits instead of 2. The proof of work adds 28 bits for a
4-byte nonce. The shorter digests shrink every Merkle node. The rest of the witness is 10,544 B of out-of-domain
coefficients, 5,824 B of tree tops, the 1,024-byte final polynomial and 345 B of outputs, control path and nonce.

**Soundness.** [`tools/soundness.py`](tools/soundness.py) prints the three soundness rows. It is RISC Zero's own
calculator (`risc0/zkp/src/prove/soundness.rs`) with the queries, the rate and the proof of work as arguments. It
adds up the errors of the permutation argument, of FRI with its batching of all 167 trace and check polynomials
into one, and of DEEP-ALI, under three assumptions:

- **Proven:** FRI's list-decoding bound, with the Johnson parameter `m ≥ 3` that gives the most bits: 12 for
  RISC Zero's parameters and 3 for these. RISC Zero fixes 16, which gives 46.0 and 39.5. Here the field sets
  this figure, not the queries: the commit-phase error grows with the square of the domain, and the degree-4
  extension of BabyBear has 124 bits. More queries or more proof of work cannot raise it, and 16 queries would
  still give 54.7.
- **Conjectured, proximity gaps:** Conjecture 8.4 of [ePrint 2020/654](https://eprint.iacr.org/2020/654) and
  Conjecture 2.3 of DEEP-FRI. The field and the domain set this one too, so the larger domain costs 2.3 bits.
- **Conjectured, toy problem:** ethSTARK's conjecture, which RISC Zero's own target uses: a query counts for
  `log2(1/rate)` bits. That is 20 · 4 + 28 = 108 bits here; the permutation argument caps the total at 102.5.

The proof of work divides the query-phase error by 2^28 under all three. Three things are outside these figures:

- The hash. A 26-byte digest has 104 bits of collision resistance, which is then the limit of any conjectured
  figure above it.
- The layers below. The receipt is no stronger than its weakest proof, and the segment, lift and join proofs
  have RISC Zero's parameters.
- Bounds newer than the calculator's, which were not checked.

As a cross-check, Theorem 1 of [ePrint 2024/1161](https://eprint.iacr.org/2024/1161) covers FRI alone, without
batching and with `m = 3`. It gives 37 proven bits for RISC Zero's parameters and 61 for these. The calculator
gets 46.8 for RISC Zero's by choosing `m = 12`, and 55.2 for these after charging 7.4 bits for the batching.

**Prover.** The last proof's domain is four times larger, and the nonce search takes 2^28 attempts on average.

**Other points on the same curve**, not built. A query less saves about 4,030 WU. 19 queries give 102.0 toy-problem
bits and 18 give 99.8, RISC Zero's own figure; the proven figure stays above 55.1. Rate 1/64 needs fewer queries again,
but its proven figure is 48.2 bits and its last proof is four times larger to produce. RISC Zero's rate and
queries with the proof of work added would have 62.1 proven bits, and no smaller proof.

### The same verifier from `gsr build`

The generator also writes its program as a source for gsr-tooling's `gsr build`
([`verifier/program.py`](verifier/program.py)). The source lists every operation with the values it reads and
makes. The hand-written field and hash code stays as single operations, and the query body is a `sub` that the
main code calls 20 times. `gsr build` then does the rest itself: it chooses the stack code around those
operations, compresses the leaf and verifies it. Every row below was verified, metered and mined:

| | Script | Spend | Varops |
|---|---:|---:|---:|
| This generator, `gsr compress` | 51,658 B | **150,424 WU** | 995,928,912 |
| `gsr build` (shared sub, the default) | 63,757 B | 162,523 WU | 986,849,063 |
| `gsr build --subs placed` | 68,319 B | 167,087 WU | 941,960,774 |

- **Unrolled size:** the tool's unrolled script is smaller, 2,221,954 B against 2,287,408 B.
- **Compression:** its stack code varies more from one place to the next, so it compresses to 12,099 B more.
- **Varops:** the spend uses 66% of its varops budget, so its weight is set by its bytes. The placed calls save
  varops, but that does not lower the weight.
- **Build time:** a build takes about 3 minutes.

So the generator stays the default, and the tooling checks it. `tools/run.py` expands the source with
`gsr build --program` and runs `gsr schedule --verify` on the final script against that program. This proves that
the script applies exactly the generator's operations to the same values. Two things are trusted rather than
checked: what the `raw` lines do, which are the Merkle steps (`IF SWAP ENDIF CAT SHA256 26 LEFT`), and what each
operation computes. The tests and the reference verifier cover those.

## What is verified

The script runs RISC Zero's `SuccinctReceipt::verify_integrity` for one statement:

- **Transcript.** Fiat–Shamir runs over padded SHA-256 (`ShaRng` with `OP_SHA256`). It is seeded with the proof
  system and circuit info. Commitment digests are 26 bytes and are mixed in padded with six zero bytes. Every seal
  word that encodes a field element is range-checked to be below the BabyBear prime; digest bytes are not.
- **Statement.** The output globals must carry the inner control root and the claim digest. `po2` must be 18.
  The code commitment must equal the control ID, and the control ID's inclusion path must lead to the control root.
- **Constraints.** The recursion circuit's constraint program (`poly_ext`, 12,359 steps, compiled into straight-line
  Script) is evaluated at the out-of-domain point. Mixed with `poly_mix`, it must equal the check polynomial times
  the vanishing factor.
- **Proof of work.** After the final polynomial, the seal gives a 4-byte nonce. It is mixed into the transcript,
  and the low 28 bits of the next transcript word must be zero.
- **20 FRI queries.** Query positions come from the transcript words after the proof of work. Each query checks
  four trace rows and three FRI layers against their Merkle commitments, combines the rows into the DEEP-ALI value,
  folds three rounds by 16, and evaluates the degree-64 final polynomial. An FRI row comes without the element
  the query reads: the script puts in the value it computed, so the row's Merkle check also checks that value.
- **Exact consumption.** Every witness item has a fixed size. The script ends with exactly one `1` on the stack.

**Hard-coded:** the recursion circuit (`RECURSION:rev1v1`, its 643 taps and constraint program from
`fixtures/circuit.json`), `po2` 18, the FRI parameters (20 queries, inverse rate 16, 28 proof-of-work bits, fold
16, final degree 64, 32-node tree tops), the `sha-256-padded-t26` hash suite, and the statement: control ID,
control root, inner control root and claim digest.
In RISC Zero the claim digest commits to the guest's image ID, its journal, its exit code and its assumptions; the
script takes it from `receipt.json` as given. Proving another statement needs a regenerated script.
[Proof parameters](#proof-parameters) gives the security these parameters have.

**Witness:** 97,777 B. The seal is 95,648 B of it, without the zero tails of its digests and without the 60
queried FRI elements. The rest is the 208-byte control-ID inclusion path, its one-byte index, and 1,920 B of DEEP
quotient hints, one per query and tap combination.

The fixture is a receipt of RISC Zero's `multi_test` guest running a 64k-cycle busy loop, with an empty journal.
Its last recursion layer is re-proved with the identity program under `sha-256-padded-t26` and the parameters
above. This suite is RISC Zero's SHA-256 suite with FIPS 180-4 padding and with every commitment digest cut to its
first 26 bytes: a Merkle node is `SHA256(preimage)[..26]`, which `OP_SHA256` and `OP_LEFT` recompute, and the
transcript keeps full SHA-256. The seal still stores digests in 32 bytes; the last six must be zero and stay out
of the witness. Stock RISC Zero hashes with the bare compression function, which Script cannot reproduce.

## How the script works

[`verifier/generate.py`](verifier/generate.py) emits the script, and a symbolic stack model in
[`verifier/script.py`](verifier/script.py) computes every `PICK` and `ROLL` depth. Reading these two files in order
gives the whole verifier:

1. **Setup** (`Gen.generate`). It replays the transcript: it absorbs the output globals and the four trace
   commitments, then draws the mix values, `poly_mix` and the out-of-domain point `z`. It checks the control-ID
   path and evaluates the constraint program. It then precomputes everything the queries share: powers of the FRI
   mix, combined coefficients, DEEP denominators, FRI round mixes and the final polynomial. Last, it checks the
   proof of work and cuts the 20 query positions from the transcript. The queries read the shared values where
   setup left them, so every query sees the same fixed block.
2. **Queries** (`Gen.query_body`). The 8,784-byte query body is declared once as a macro. It is called 20 times,
   once per query position taken from the transcript. Each call consumes its 15 witness items.
3. **Field arithmetic** ([`verifier/field.py`](verifier/field.py), [`verifier/packed.py`](verifier/packed.py)).
   A BabyBear⁴ element is one integer with four 96-bit lanes, so an extension multiplication is one `OP_MUL`
   followed by a lane-wise reduction. The generator tracks an upper bound for every value. It inserts a reduction
   only where a bound would overflow, and it fails if any reduction would run outside its proven range. Words are
   moved into lanes with `SUBSTR` and `CAT`. The same packing evaluates all taps of a register at once: each
   coefficient is multiplied by one constant that holds the register's back-step powers in 384-bit blocks, and the
   blocks of the sum are split off.
4. **No inversions.** For each query and tap combination, the prover supplies the DEEP quotient `q`. The script
   checks `q · D(x) = tot(x) − U(x)` and range-checks `q`. A wrong hint fails, so the hints need no trust.

Every check ends in one `VERIFY` (fused into `NUMEQUALVERIFY` or `EQUALVERIFY` where Script has one) and has a
label: its kind from `generate.CHECKS` (`size`, `range`, `po2`, `outputs`, `code root`, `control path`,
`constraint`, `z4`, `pow`, `merkle`, `deep`, `final`), followed for repeated kinds by the item or tap
combination, as in `merkle:data` or `deep:2`. There are 60 labels. Tests can disable labelled checks to show
which one rejects a bad witness; the verifier disables none.

The generator makes two passes. The first counts how often each value is read. The second turns each value's last
read into a `ROLL`. Without the second pass, the plain script would be 135,999 B and weigh 234,767 WU.

[`verifier/reference.py`](verifier/reference.py) is a pure-Python port of RISC Zero's verifier. It is the
specification the generator follows, and it computes the DEEP hints. The script is stricter in three places: it
accepts only `po2` 18, only a one-byte control index with exactly eight path digests, and only an out-of-domain
point whose fourth power is outside the base field (the chance that an honest proof fails this is negligible).

### Opcodes beyond BIP 440/441

The verifier needs one feature beyond BIP 440 and BIP 441: **reusable macros** (`OP_MACRO` 0xd0 declarations and
`OP_CALLMACRO` 0xd1 references, from the GSR reusable-macros draft). The plain script declares 28 macros: the query
body, routines for extension multiplication, canonical form, Barrett reduction, subtraction (two bounds), moving four
words into lanes (three strides) and splitting packed tap values, and the 18 constants of the tap evaluation.
Unrolled, the script is 2.29 MB, 21 times the plain script, so it cannot fit in a standard transaction without
macros. The script uses none of the other opcodes on the `gsr` branch: no `OP_TX`, `OP_CHECKSIGFROMSTACK`,
`OP_TWEAKADD` or `OP_BYTEREV`.

The executed opcodes are `CAT`, `SUBSTR`, `LEFT`, `RIGHT`, `AND`, `OR`, `XOR`, `MUL`, `MOD`, `LSHIFT`, `RSHIFT` and
`2DIV`, which BIP 441 restores, plus `ADD`, `SUB`, `SHA256`, `SIZE`, `NUMEQUALVERIFY`, `EQUALVERIFY`, `VERIFY`,
`IF`/`ENDIF` and the stack ops.

## Reproduce

You need Python 3.10 or newer (standard library only), git, CMake, Boost headers, a C++20 compiler and Rust
(`cargo`). On macOS: `brew install cmake boost`.

```bash
tools/build.sh
```

This builds the pinned node (`bitcoind`, `bitcoin-cli`, `bitcoin-util`), the stack meter and the `gsr` CLI from
[bitcoin-gsr/gsr-tooling](https://github.com/bitcoin-gsr/gsr-tooling) at `3270914`, all into `build/`. Set
`GSR_NODE_REPO` or `GSR_TOOLING_REPO` to clone from a local mirror.

```bash
python3 tools/run.py
```

This generates the script and witness, compresses the script with `gsr compress`, and checks that it unrolls
unchanged. It checks the script with `gsr check`, and checks with `gsr schedule --verify` that it computes the
program in `build/verifier.gsr`. It then meters the complete spend, starts a throwaway regtest node with Tapleaf
0xC2 active, and funds, accepts and mines the spend. Add `--plain` to skip compression, or `--no-regtest` to only
meter. The report goes to `build/report.json`. To spend the script that `gsr build` compiles from the same source
instead:

```bash
build/tools/bin/gsr build build/verifier.gsr -o build/tool.hex
```

```bash
python3 tools/run.py --script build/tool.hex --as-is
```

```bash
python3 -m unittest discover -s tests -v
```

The tests take about a minute. The valid receipt must pass under `bitcoin-util evalscript` with its exact
budget, and fail with a budget one varop below what it uses. Each tampered case names the check label it targets
and must be rejected twice: by the verifier, and by the verifier with every other check disabled, where a `VERIFY`
must fail. Every label but `z4` is targeted, so each check rejects something on its own:

- every witness item padded with a zero byte (`size:<item>`, 28 checks), plus control index 256 and a truncated
  `out`;
- a non-canonical word, `x + P`, as the first, second and last word of each item that holds field elements
  (`range:<item>`, 11);
- a flipped word in each of query 0's four trace rows and three FRI rows (`merkle:<row>`, 7), plus seal changes to
  query 0's accum Merkle path and the last query's FRI path;
- a flipped word in each of query 0's six DEEP hints (`deep:<combination>`);
- query 0's FRI value plus one in each lane: through the first hint for the value put into the first FRI row
  (`merkle:fri0`), and carried through one, two and three folds, by adding the same to the rows, for the values
  put into the later rows (`merkle:fri1`, `merkle:fri2`) and compared with the final polynomial (`final`);
- seal changes to `po2` (`po2`), to the first and last words of the inner control root and of the claim digest in
  the output globals (`outputs`), to the code commitment (`code root`) and to the out-of-domain coefficients
  (`constraint`); an FRI commitment, the final polynomial and the nonce change the proof-of-work word, and a
  nonce the test searches for zeroes only its low 20 bits (`pow`);
- another statement: the claim digest, its last byte, the inner control root and its last word (`outputs`); the
  control root (`control path`);
- the control-ID inclusion proof: a path digest and the index (`control path`).

The reference verifier must reject every seal, statement and inclusion-proof case. Each single-check script must
accept the valid witness. A missing item must fail on an empty stack and an extra item on the final one-item rule.
A nonzero digest tail, which the witness leaves out, must be rejected by the reference verifier and the witness
builder in the seal, and by the generator in the statement. No case targets `z4`: no change to the proof moves
the out-of-domain point into the base field. The width of the proof-of-work mask is pinned from both sides, but
not exactly: the weak nonce shows it is more than 20 bits, and the fixture's proof-of-work word `0x90000000`
shows it is at most 28.

Cases for the pinned statement run against the plain script and, after `tools/run.py`, against the compressed one;
the other-statement cases and the single-check scripts are plain only.

The meter ([`tools/meter.cpp`](tools/meter.cpp)) exists only because Core does not report stack peaks. It compiles
the node's own `interpreter.cpp` with two observational hooks: one counts `OP_SHA256`, one records peaks before
Core's size check. Its weight, budget and varops match `bitcoin-util evalscript` and `decoderawtransaction`.

### Regenerating the fixture

The pinned receipt was produced with [`prover/risc0-v3.0.6.patch`](prover/risc0-v3.0.6.patch), which is the source
repository's two patches to RISC Zero v3.0.6 cut down to what the fixture needs. It adds:

- the `sha-256-padded-t26` hash suite;
- FRI parameters that can be set for one proof (queries, rate, proof-of-work bits, tree top size), where RISC Zero
  has constants; the defaults are RISC Zero's values;
- the proof of work in the FRI prover and verifier, and a bound on `po2` that keeps the larger domain within
  BabyBear's roots of unity;
- an ignored test, `gsr_fixture`, that proves the busy loop, re-proves it under the new suite and parameters,
  verifies it natively, checks that RISC Zero's parameters reject it, and writes `receipt.json` and `seal.bin`;
- a `RISC0_SKIP_METAL` switch to skip Metal kernels on hosts without Apple's Metal toolchain; local builds here
  need it.

The guest needs the RISC Zero toolchain (`rzup`). The build takes about 12 minutes and the fixture test one to
two minutes on 14 cores. The build downloads `recursion_zkr.zip`; if the download fails, set
`RECURSION_SRC_PATH` to a copy with SHA-256 `744b999f0a35b3c86753311c7efb2a0054be21727095cf105af6ee7d3f4d8849`.

A regenerated receipt has the same control ID, control root, inner control root, post state and witness item
sizes. The guest's image ID (`claim.pre`) depends on how the guest ELF was built, and the guest links the patched
`risc0-zkp`, so the claim digest and the seal can differ from the pinned ones. The generator reads the statement
from `receipt.json`, so the runner and tests work on a regenerated fixture unchanged.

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
            reference.py (Python verifier), witness.py (seal split, DEEP hints), program.py (gsr build source)
tools/      build.sh, run.py, node.py (Taproot spend, evalscript, regtest), meter.cpp, build_meter.py,
            extract_circuit.py, soundness.py (the soundness figures)
tests/      test_verifier.py
prover/     risc0-v3.0.6.patch
reports/    measured runs: plain.json, compress.json, gsr-build.json, gsr-build-placed.json
```

## Changes to the generator

The source repository's script and this one differ as follows. With RISC Zero's parameters (`main`, `48bf0d9`),
the changes together take the plain script from 160,600 B to 109,178 B, the compressed one from 91,550 B to
51,483 B, the default spend from 321,376 WU to 281,308 WU, and its varops from 1,829,034,486 to 1,553,766,101.
The source repository measured 388,398 WU for its plain script on the older `gsr-full` node (`d279905`).

- **Fixed: a malleable control index.** The index item had no size check, and Script arithmetic accepts
  zero-padded numbers, so anyone relaying the spend could pad it: same txid, new wtxid, more weight. The index is
  now exactly one byte, which also bounds it below 256.
- **Constraint steps on demand.** Each arithmetic step of the constraint program is evaluated right before its first
  use instead of in file order, so its operands are near the top of the stack. Alone this saved 13,187 WU.
- **Packed tap evaluation**, as described above, instead of one multiply-and-add per tap and coefficient.
- **Words into lanes with `SUBSTR` and `CAT`** in one macro per stride, instead of a mask and a wide
  multiplication; this alone saves about a tenth of the varops.
- **One Barrett width** (inputs below 2^78) instead of ten; the per-call varops barely differed.
- **Fused opcodes.** `NUMEQUALVERIFY` and `EQUALVERIFY` replace `NUMEQUAL VERIFY` and `EQUAL VERIFY`, and size
  checks no longer copy the item.
- **Two subtraction macros**, for small and large subtrahends, and no other subtraction code. They add the same
  multiple of the prime to every lane, also for scalars.
- **Smaller pieces.** An extension multiplication without two `SWAP`s, `LEFT` and `RIGHT` where a substring starts or
  ends at the edge, and a direct push of the byte `0x81` (`OP_1NEGATE` is `OP_SUCCESS` in leaf 0xC2, and the node
  accepts the direct push).
- **No constant pool.** Constants are written where they are used: wide ones are mostly zero bytes, so `LSHIFT` and
  `ADD` build them from their nonzero bytes, and the 18 tap-evaluation constants are macros. Constants
  picked from a pool sit at a different depth at each use, so they compress badly.
- **Wider multiplication inputs.** An extension multiplication needs the product of its operand bounds below about
  2^72.9, with one offset per lane, instead of a limit on each operand. Scalar products may reach 2^74.
- **Tighter reduction output.** The Barrett output is bounded by 2P instead of 4P (it is at most 1.67P), so the
  canonical form takes one conditional subtraction instead of two. A reduction made for a product is kept for later
  uses.
- **Final polynomial in blocks.** Horner's rule in the 16th power of the point, on blocks of 16 coefficients, needs
  16 powers instead of 63.
- **Short range masks for the output globals**, which are 132 bytes, instead of the masks sized for the coefficients.
- **Liveness.** A value moved by its last planned read keeps the plan of the copy it replaces. Before, 56 values
  were never consumed.
- **Operand order.** Additions and multiplications fetch the operand nearer the top first.
- **No altstack copy.** The queries read setup's values in place instead of a compacted copy.
- **Labelled checks**, so tests can show which check rejects each case.

The proof parameters changed these things in the script, which is 175 B larger compressed than on `main`:

- **Proof of work**: one size check, one transcript mix and one masked comparison.
- **26-byte digests**: `26 LEFT` after every commitment hash, and tree-top offsets in steps of 26. The transcript
  mixes a digest with one `XOR`, which keeps the longer operand's size.
- **Power tables for 22-bit positions.** Every domain size is now 2 modulo 4 bits, so the powers of a domain
  generator come from one 4-entry table for the position's low two bits and a 16-entry table for each nibble above.
- **FRI rows without the queried element.** The script puts the value it computed into the row before the Merkle
  check, which replaces the comparison of that element with the value. This saves 54 witness bytes per query, 48
  of data and 6 of item lengths, and 1,006 WU in all.

## What was cut from the source repository, and why

The goal was to keep only the verifier, so a reader can follow it in one sitting.

- **Base version.** `main` uses the stock-parameter generator from upstream `risc0-succinct/`: a receipt from
  RISC Zero's unmodified recursion circuit with only the hash suite changed. This branch adds the kind of
  parameters that upstream's parametrized generator and rollup verifier (`verifier.py`, `verifier_leaf.py`) use;
  those have 18 queries where this has 20, and reach about 169,000 WU for the verifier spend alone after
  `gsr anchor` and `gsr compress`. Unlike them, this script still checks the control-ID inclusion path. The rollup
  verifier is bound to the bridge's journal format and is left out.
- **Covenant mode and the privacy rollup.** `covenant.py`, the `OP_TX` claim binding, the covenant fixture and
  everything under `privacy-rollup/` are not part of verifying a proof.
- **Recursive Stwo.** This second verifier is a separate Rust workspace with its own fixtures, vendored crates and
  lowering. It does not separate cleanly.
- **Native differential test.** `differential.py` ran RISC Zero's native verifier on 34 negative cases and compared
  264 intermediate values. It needs a patched RISC Zero build. Here the reference verifier and the script are
  cross-checked; the native comparison stays in the source repository's `reports/differential.txt`.
- **Repo-local compressor.** `compress.py`, `check_compression.py` and `compare_deflate.py` are replaced by
  gsr-tooling's `gsr compress`, `gsr unroll` and `gsr check`. `gsr anchor`, which rewrites deep stack reads to count
  from the stack bottom, is not used: it saves weight, but the script that runs is then no longer the generated one
  byte for byte, and it takes minutes.
- **Meter and transaction tooling.** The C++ meter and its stage snapshots and opcode histograms are reduced to
  stack peaks and SHA-256 counts. Core's Python functional-test framework is replaced by about 100 lines of
  standard-library Taproot code. The `bitcoin` submodule is replaced by a pinned commit in `tools/build.sh`.
- **RISC Zero patch.** Upstream's two patches (1,323 lines, and 883 for the parameters) became one of 926. It
  keeps the truncated padded suite, the FRI parameters, the proof of work and one fixture test, and adds the
  `RISC0_SKIP_METAL` switch. It drops the trace instrumentation, operation counters, covenant guest, native-oracle
  test and the `identity_sha256_padded` host API.
- **Research notes** (`gsr-opcodes.md`, `next-verifiers.md`, sizing and measurement notes) are not needed to run or
  read the verifier.

## Review suggestions not taken

Five rounds of independent correctness and minimalism reviews ran on `main`. The changes made after the fifth
round (constraint steps on demand, two subtraction macros, no constant pool, the new bounds and the blocked final
polynomial) pass the tests but were not reviewed again. A sixth and a seventh round reviewed the change of proof
parameters on this branch. What the seventh led to (the one-`XOR` transcript mix, the one-lane FRI cases and two
trims of the patch) passes the tests but was not reviewed again. The suggestions below were left out on purpose.
Savings were measured on the version under review at the time.

- **Horner-form constraint evaluation with an inverse hint.** It saves about 1 kB of compressed script and 14
  million varops, but adds a 14th setup item and a second identity to check.
- **Reducing sums of extension products once.** It saves about 91 million varops but adds 239 WU and a third kind of
  value with its own bound rule, and varops do not bind.
- **Reading the query position inside the query macro.** It shrinks only the plain script; the compressed script
  does not change.
- **Cutting trace rows into 16-word chunks before reading words.** It saves about 14 million varops and almost no
  weight, for more code.
- **The plain script as the default, with `gsr` optional.** The default stays `gsr compress`, so the numbers
  compare with the GSR Groth16 verifier PoC, which uses the same tooling.
- **Dropping the stack meter.** Stack peaks are one of the reported measurements.
- **Dropping the control-ID inclusion check.** Both its ends are constants, so it can only reject a malformed
  witness, at a cost of 209 witness bytes and 8 SHA-256 calls. It stays so that the script does what RISC Zero's
  `verify_integrity` does.
- **One DEEP hint per query instead of six.** It would remove 1,600 witness bytes at 20 queries; the script change
  was not measured. Left out to keep the hints per tap combination, as the reference computes them.
- **Pinning the reference verifier's rejections to a check.** Its errors are coarse (`InvalidProof` covers most
  checks), so the tests compare only its verdicts.
- **One-lane tests for the DEEP and constraint checks.** The FRI rows and the final check have them; for these
  two, a change in one lane of the compared value needs intermediate values the reference does not expose. Each
  is one `NUMEQUALVERIFY` on a whole packed value.
- **Moving the history sections (changes, cuts, these suggestions) out of the README.** The README is meant to
  say what was cut and why.
- **Sharing `compact()` between `tools/node.py` and `verifier/script.py`.** The duplicate keeps `tools/node.py`
  independent of `verifier/`.
- **Deriving the later rounds' domain points from the first.** Measured at 71 WU: `gsr compress` already shares
  the power tables.
- **One Merkle-path item per query.** Measured at 59 WU: it saves 280 B of item lengths, but the offsets compress
  worse and the script grows 223 B.
- **Pinning the proof-of-work mask to exactly 28 bits in the tests.** A nonce that zeroes 27 bits takes 2^27
  attempts to find and fits only one fixture.
- **Dropping `claim`, `journal` and `verifier_parameters` from `receipt.json`.** No code reads them, but they say
  what the claim digest commits to.
- **Rebuilding the output globals from the statement instead of comparing them.** Measured at 243 WU. The
  statement would then be bound only through the transcript, and the `po2` and `outputs` checks would be gone,
  with nothing left for a test to target.
- **Checking zero digest tails in the native verifier's control-ID path, and updating the patched prover's
  soundness log and `circuit_debug` block, which still assume RISC Zero's parameters.** The patch changes the
  native verifier only where the seal needs it to agree with the reference verifier: the digest tails in the
  seal and the bound on `po2`.
- **Dropping the patch's parameter assertions, and its check that RISC Zero's parameters reject the proof.**
  They guard the parameters against misuse and show that the proof depends on them.

## License

MIT, as in the source repository; see [`LICENSE`](LICENSE). The file the RISC Zero patch adds
(`sha_padded.rs`) carries RISC Zero's Apache-2.0 header, as in the source repository's patch.
