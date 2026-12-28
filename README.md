# A STARK verifier in GSR Bitcoin Script

This repository verifies one RISC Zero STARK proof inside one Bitcoin transaction. The proof is a RISC Zero v3.0.6
succinct receipt. The verifier is a Tapleaf 0xC2 script, which runs under the Great Script Restoration (GSR)
proposals: the BIP 440 varops budget, the opcodes BIP 441 restores, and the reusable-macros draft. The spend weighs
**281,308 WU**, uses **1,553,766,101 varops** of its 2,812,580,000 budget, is accepted under standard policy and is
mined on regtest.

> **Warning: research code. Do not use it in production.**
>
> This is an experimental research artifact. It has not been audited or independently reviewed for
> cryptographic or implementation security. It targets proposed consensus changes (Tapleaf 0xC2) that are not
> part of Bitcoin. The verifier is fixed-shape: it checks one pinned proof statement, with hard-coded circuit
> commitments and FRI parameters, not arbitrary STARK proofs. Its public inputs are pinned too, unless
> `tools/run.py --journal-digest` takes a guest's journal digest from the stack. Use it at your own risk; see
> [`LICENSE`](LICENSE) for the disclaimer of warranty and liability.

Two more verifiers sit beside it, for ZisK, a RISC-V zkVM over Goldilocks. `zisk/` checks ZisK's last proof
directly, at 266,853–294,663 WU. `wrapper/` replaces that proof by two smaller steps and checks the second, at
**53,701 WU for 100 proven bits** under an argument of its own that nobody outside has reviewed
([`wrapper/README.md`](wrapper/README.md)). Other parameter sets for the RISC Zero verifier are on branches:
`proof-size` (161,727 WU at 100 proven bits) and `rate-16`.

The code is extracted from [zkpinbtc/gsr-stark-verifier](https://github.com/zkpinbtc/gsr-stark-verifier)
(`risc0-succinct/`, upstream `a10f734`). [Changes to the generator](#changes-to-the-generator) lists where the
script now differs from that repository's.

## Measurements

The complete transaction (one input, one output) was metered by Core's interpreter and then funded, accepted with
`testmempoolaccept` and mined on activated regtest. The node is
[bitcoin-gsr/bitcoin](https://github.com/bitcoin-gsr/bitcoin) branch `gsr` at `de567461d0`.

| | plain | `gsr compress` (default) |
|---|---:|---:|
| Script | 109,178 B | 51,483 B |
| Witness | 762 items, 227,725 B | same |
| Transaction weight | 339,005 WU | **281,308 WU** |
| Varops used / budget | 1,511,815,901 / 3,389,550,000 (45%) | **1,553,766,101** / 2,812,580,000 (55%) |
| Unrolled script (limit 4,000,000 B) | 3,265,110 B | 3,265,110 B |
| Macro references visited | 22,708 | 120,643 |
| Peak stack + altstack entries (limit 32,768) | 2,253 | 2,253 |
| Peak stack + altstack bytes | 385,644 | 385,644 |
| Largest element | 16,384 B | 16,384 B |
| SHA-256 calls | 4,712 | 4,712 |

Both fit the 400,000 WU standard limit. The varops budget is 10,000 × weight minus 500,000 for the leaf's
commitment check, so a smaller script also gets a smaller budget. `gsr compress` moves repeated instruction
sequences into macros and unrolls to exactly the generated script. It saves weight but costs varops: unrolling is
charged for every macro reference and every instruction it substitutes, plus the bytes it writes. The
machine-readable reports are in [`reports/`](reports/).

The 762 witness items are 12 setup items and 15 items for each of the 50 queries. Together they hold the
222,668-byte seal, 4,800 bytes of DEEP quotient hints, the 256-byte control-ID inclusion path and its one-byte
index. The source repository measured 388,398 WU for its plain script on the older `gsr-full` node (`d279905`).

### The same verifier from `gsr build`

The generator also writes its program as a source for gsr-tooling's `gsr build`
([`verifier/program.py`](verifier/program.py)). The source lists every operation with the values it reads and
makes. The hand-written field and hash code stays as single operations, and the query body is a `sub` that the
main code calls 50 times. `gsr build` then does the rest itself: it chooses the stack code around those
operations, compresses the leaf and verifies it. Every row below was verified, metered and mined:

| | Script | Spend | Varops |
|---|---:|---:|---:|
| This generator, `gsr compress` | 51,483 B | **281,308 WU** | 1,553,766,101 |
| `gsr build` (shared sub, the default) | 63,632 B | 293,457 WU | 1,598,819,669 |
| `gsr build --subs placed` | 68,074 B | 297,901 WU | 1,491,446,679 |
| `gsr build --cost varops` | 68,553 B | 298,380 WU | 1,488,788,359 |

- **Unrolled size:** the tool's unrolled script is smaller, 3,207,586 B against 3,265,110 B.
- **Compression:** its stack code varies more from one place to the next, so it compresses to 12,149 B more.
  `gsr compress` gives the same two sizes from the fully unrolled scripts, so the difference is in the scheduling,
  not the compressor.
- **Varops:** the spend uses 55% of its varops budget, so its weight is set by its bytes. The placed calls save
  varops, but that does not lower the weight.
- **Build time:** a build takes 6 minutes, or 27 with `--cost varops`.

So the generator stays the default, and the tooling checks it. `tools/run.py` expands the source with
`gsr build --program` and runs `gsr schedule --verify` on the final script against that program. This proves that
the script applies exactly the generator's operations to the same values. Two things are trusted rather than
checked: what the `raw` lines do, which are the Merkle steps (`IF SWAP ENDIF CAT SHA256`) and the FRI fold's
computed `PICK`, and what each operation computes. The tests and the reference verifier cover those.

## What is verified

The script runs RISC Zero's `SuccinctReceipt::verify_integrity` for one statement:

- **Transcript.** Fiat–Shamir runs over padded SHA-256 (`ShaRng` with `OP_SHA256`). It is seeded with the proof
  system and circuit info. Every seal word that encodes a field element is range-checked to be below the BabyBear
  prime; digest words are not.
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
In RISC Zero the claim digest commits to the guest's image ID, its journal, its exit code and its assumptions; the
script takes it from `receipt.json` as given. Proving another statement needs a regenerated script. Conjectured
security is about 97 bits, as in stock RISC Zero.

**Witness:** the seal, the control-ID inclusion path and index, and one DEEP quotient hint per query and tap
combination.

The fixture is a receipt of RISC Zero's `multi_test` guest running a 64k-cycle busy loop, with an empty journal.
Its last recursion layer is re-proved with the identity program under `sha-256-padded`. This suite is RISC Zero's
SHA-256 suite with FIPS 180-4 padding, so every Merkle and transcript digest is a plain `SHA256(preimage)` that
`OP_SHA256` can recompute. Stock RISC Zero hashes with the bare compression function, which Script cannot reproduce.

### A guest image instead of one claim

With the claim digest as a constant, the script accepts one proof. `generate_script(receipt, image_id=...)` emits
the verifier for every run of one guest instead. The image ID is then the constant, and the script takes one more
item on top of the stack: the SHA-256 of a journal. It computes the claim of that guest halting with exit code 0 on
that journal, with no input and no assumptions, and requires the output globals to carry it:

```
claim = SHA256(SHA256("risc0.ReceiptClaim") ‖ 0^32 ‖ image ID ‖ halted state ‖
               SHA256(SHA256("risc0.Output") ‖ journal digest ‖ 0^32 ‖ 02 00) ‖ 0^8 ‖ 04 00)
```

A script that runs this verifier after its own checks leaves there the digest of the journal it expects, which
binds the proof to that public output. Control ID, control root and inner control root stay those of `receipt`;
they are the same for every guest. The item's size is not checked: a digest of another length gives a claim no
proof carries.

`tools/run.py --journal-digest` spends this verifier for the fixture's guest, with the journal digest as the last
witness item. The compressed script is 51,881 B (398 B more than for the pinned claim) and the spend weighs
281,739 WU with 1,555,787,391 varops; it was accepted under standard policy and mined on regtest
([`reports/journal-digest.json`](reports/journal-digest.json)).

## How the script works

[`verifier/generate.py`](verifier/generate.py) emits the script, and a symbolic stack model in
[`verifier/script.py`](verifier/script.py) computes every `PICK` and `ROLL` depth. Reading these two files in order
gives the whole verifier:

1. **Setup** (`Gen.generate`). It replays the transcript: it absorbs the output globals and the four trace
   commitments, then draws the mix values, `poly_mix` and the out-of-domain point `z`. It checks the control-ID
   path and evaluates the constraint program. It then precomputes everything the queries share: powers of the FRI
   mix, combined coefficients, DEEP denominators, FRI round mixes and the final polynomial. The queries read
   these values where setup left them, so every query sees the same fixed block.
2. **Queries** (`Gen.query_body`). The 7,972-byte query body is declared once as a macro. It is called 50 times,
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
`constraint`, `z4`, `merkle`, `deep`, `fri`, `final`), followed for repeated kinds by the item, tap combination or
FRI round, as in `merkle:data` or `fri:2`. There are 61 labels. Tests can disable labelled checks to show which one
rejects a bad witness; the verifier disables none.

The generator makes two passes. The first counts how often each value is read. The second turns each value's last
read into a `ROLL`. Without the second pass, the plain script would be 135,019 B and weigh 364,846 WU.

[`verifier/reference.py`](verifier/reference.py) is a pure-Python port of RISC Zero's verifier. It is the
specification the generator follows, and it computes the DEEP hints. The script is stricter in three places: it
accepts only `po2` 18, only a one-byte control index with exactly eight path digests, and only an out-of-domain
point whose fourth power is outside the base field (the chance that an honest proof fails this is negligible).

### Opcodes beyond BIP 440/441

The verifier needs one feature beyond BIP 440 and BIP 441: **reusable macros** (`OP_MACRO` 0xd0 declarations and
`OP_CALLMACRO` 0xd1 references, from the GSR reusable-macros draft). The plain script declares 28 macros: the query
body, routines for extension multiplication, canonical form, Barrett reduction, subtraction (two bounds), moving four
words into lanes (three strides) and splitting packed tap values, and the 18 constants of the tap evaluation.
Unrolled, the script is 3.27 MB, 30 times the plain script, so it cannot fit in a standard transaction without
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

- every witness item padded with a zero byte (`size:<item>`, 27 checks), plus control index 256 and a truncated
  `out`;
- a non-canonical word, `x + P`, as the first, second and last word of each item that holds field elements
  (`range:<item>`, 11);
- a flipped word in each of query 0's four trace rows and three FRI rows (`merkle:<row>`, 7), plus seal changes to
  query 0's accum Merkle path and the last query's FRI path;
- a flipped word in each of query 0's six DEEP hints (`deep:<combination>`); the first hint plus one in each
  lane, against the FRI layer check alone (`fri:0`);
- query 0's FRI rows of rounds 0, 1 and 2 shifted by a constant in each lane, which moves the folded value that
  the next round (`fri:1`, `fri:2`) or the final polynomial (`final`) is compared with;
- seal changes to `po2` (`po2`), to the first and last words of the inner control root and of the claim digest in
  the output globals (`outputs`), to the code commitment (`code root`) and to the out-of-domain coefficients
  (`constraint`); an FRI commitment and the final polynomial move every query position, so query 0's accum Merkle
  check rejects them;
- another statement: the claim digest, its last byte, the inner control root and its last word (`outputs`); the
  control root (`control path`);
- the control-ID inclusion proof: a path digest and the index (`control path`).

The verifier for a guest image has its own cases: it must accept the fixture's journal digest with its exact
budget, and reject another journal digest and the script for another image, each also by the `outputs` check alone.

The reference verifier must reject every seal, statement and inclusion-proof case. Each single-check script must
accept the valid witness. A missing item must fail on an empty stack and an extra item on the final one-item rule.
No case targets `z4`: no change to the proof moves the out-of-domain point into the base field. Cases for the pinned
statement run against the plain script and, after `tools/run.py`, against the compressed one; the other-statement
cases and the single-check scripts are plain only.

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
work on a regenerated fixture unchanged. A receipt regenerated here with toolchain 1.97.0 had a different image ID
and passed the reference verifier and the plain script of the time.

```bash
git clone https://github.com/risc0/risc0 && cd risc0 && git checkout 1cc70cf05033a79ebc90f07c679cb4bd1cd301b9
```

```bash
git apply ../gsr-stark-verifier/prover/risc0-v3.0.6.patch
```

```bash
RISC0_SKIP_METAL=1 GSR_FIXTURE_DIR=$PWD/../gsr-stark-verifier/fixtures cargo test --release -p risc0-zkvm --features prove --lib gsr_fixture -- --ignored --nocapture
```

`fixtures/circuit.json` comes from RISC Zero's generated circuit sources: run
`python3 tools/extract_circuit.py <risc0 checkout>`.

## Layout

```
fixtures/   receipt.json, seal.bin (the pinned receipt); circuit.json (recursion circuit taps and constraints)
verifier/   generate.py (script + witness), script.py (assembler), field.py, packed.py, babybear.py,
            reference.py (Python verifier), witness.py (seal split, DEEP hints), program.py (gsr build source)
tools/      build.sh, run.py, node.py (Taproot spend, evalscript, regtest), meter.cpp, build_meter.py,
            extract_circuit.py
tests/      test_verifier.py
prover/     risc0-v3.0.6.patch
reports/    measured runs: plain.json, compress.json, gsr-build.json, journal-digest.json
zisk/       a separate verifier, for ZisK's last proof at 128 proven bits (see zisk/README.md)
wrapper/    ZisK's last proof replaced by two steps, 53,701 WU at 100 proven bits (see wrapper/README.md)
```

## Changes to the generator

The source repository's script and this one differ as follows. Together the changes take the plain script from
160,600 B to 109,178 B, the compressed one from 91,550 B to 51,483 B, the default spend from 321,376 WU to
281,308 WU, and its varops from 1,829,034,486 to 1,553,766,101.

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

## What was cut from the source repository, and why

The goal was to keep only the verifier, so a reader can follow it in one sitting.

- **Base version.** This repository uses the stock-parameter generator from upstream `risc0-succinct/`. Smaller
  variants exist. The rollup verifier (`verifier.py` and `verifier_leaf.py`) and the parametrized generator it uses
  reach about 169,000 WU for the verifier spend alone, after `gsr anchor` and `gsr compress`. They get there with
  different FRI parameters: 18 queries, blowup 16, 28-bit grinding and 26-byte truncated digests. That needs an
  883-line patch to RISC Zero, on top of the 1,323-line base patch, with process-wide FRI parameters, a grinding
  search and a nonstandard hash suite, and the rollup version is also bound to the bridge's journal format. The
  script's structure is the same in all of them, and most of the savings come from the parameters. The stock
  version verifies a receipt from RISC Zero's unmodified recursion circuit with only the hash suite changed, which
  is the clearer starting point.
- **Covenant mode and the privacy rollup.** `covenant.py`, the `OP_TX` claim binding, the covenant fixture and
  everything under `privacy-rollup/` are not part of verifying a proof. What is kept of the binding is the claim
  computed from a journal digest on the stack ([A guest image instead of one claim](#a-guest-image-instead-of-one-claim));
  where that digest comes from is the calling script's business.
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
- **RISC Zero patch.** The patch went from 1,323 lines to 372. It keeps the padded suite and one fixture test, and
  adds the `RISC0_SKIP_METAL` switch. It drops the trace instrumentation, operation counters, covenant guest,
  native-oracle test and the `identity_sha256_padded` host API.
- **Research notes** (`gsr-opcodes.md`, `next-verifiers.md`, sizing and measurement notes) are not needed to run or
  read the verifier.

## Review suggestions not taken

Five rounds of independent correctness and minimalism reviews ran on this repository. The changes made after the
fifth round (constraint steps on demand, two subtraction macros, no constant pool, the new bounds and the blocked
final polynomial) pass the tests but were not reviewed again. The suggestions below were left out on purpose.
Savings were measured on the version under review at the time.

- **Horner-form constraint evaluation with an inverse hint.** It saves about 1 kB of compressed script and 14
  million varops, but adds a 13th setup item and a second identity to check.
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
  witness, at a cost of 257 witness bytes and 8 SHA-256 calls. It stays so that the script does what RISC Zero's
  `verify_integrity` does.
- **One DEEP hint per query instead of six.** Estimated, not measured, to save about 4,000 WU. Left out to keep the
  hints per tap combination, as the reference computes them.
- **Pinning the reference verifier's rejections to a check.** Its errors are coarse (`InvalidProof` covers most
  checks), so the tests compare only its verdicts.
- **One-lane tests for the DEEP and constraint checks.** The FRI and final checks have them; for these two, a
  change in one lane of the compared value needs intermediate values the reference does not expose. Each is one
  `NUMEQUALVERIFY` on a whole packed value.
- **Moving the history sections (changes, cuts, these suggestions) out of the README.** The README is meant to
  say what was cut and why.
- **Sharing `compact()` between `tools/node.py` and `verifier/script.py`.** The duplicate keeps `tools/node.py`
  independent of `verifier/`.

## License

MIT, as in the source repository; see [`LICENSE`](LICENSE). The file the RISC Zero patch adds
(`sha_padded.rs`) carries RISC Zero's Apache-2.0 header, as in the source repository's patch.
