# A STARK verifier in GSR Bitcoin Script

This repository verifies one RISC Zero STARK proof inside one Bitcoin transaction. The proof is a RISC Zero v3.0.6
succinct receipt whose last recursion layer is re-proved with [parameters chosen for a small proof at RISC Zero's
own soundness](#proof-parameters): 20 FRI queries at rate 1/16, a 20-bit proof of work before each challenge that
has one, and 26-byte digests. The verifier is a Tapleaf 0xC2 script, which runs under the Great Script
Restoration (GSR) proposals: the BIP 440 varops budget, the opcodes BIP 441 restores, and the reusable-macros
draft. The spend weighs **150,472 WU**, uses **994,365,411 varops** of its 1,504,220,000 budget, is accepted
under standard policy and is mined on regtest. With RISC Zero's own parameters the same verifier's spend weighs
281,308 WU (`main`, commit `48bf0d9`).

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
| Script | 110,297 B | 51,657 B |
| Witness | 318 items, 97,821 B | same |
| Transaction weight | 209,114 WU | **150,472 WU** |
| Varops used / budget | 961,792,911 / 2,090,640,000 (46%) | **994,365,411** / 1,504,220,000 (66%) |
| Unrolled script (limit 4,000,000 B) | 2,287,547 B | 2,287,547 B |
| Macro references visited | 15,538 | 81,851 |
| Peak stack + altstack entries (limit 32,768) | 1,808 | 1,808 |
| Peak stack + altstack bytes | 255,777 | 255,777 |
| Largest element | 16,384 B | 16,384 B |
| SHA-256 calls | 2,366 | 2,366 |

Both fit the 400,000 WU standard limit. The varops budget is 10,000 × weight minus 500,000 for the leaf's
commitment check, so a smaller script also gets a smaller budget. `gsr compress` moves repeated instruction
sequences into macros and unrolls to exactly the generated script. It saves weight but costs varops: unrolling is
charged for every macro reference and every instruction it substitutes, plus the bytes it writes. The
machine-readable reports are in [`reports/`](reports/).

The 318 witness items are 18 setup items and 15 items for each of the 20 queries.

## Proof parameters

RISC Zero proves a guest in layers: segment proofs, then lift and join proofs of the recursion circuit, then one
last recursion proof that the verifier checks. Only that last proof has other parameters here. The proofs below
it, the recursion circuit and the inner control root are RISC Zero's.

| | RISC Zero v3.0.6 (`main`, `48bf0d9`) | rate 1/128 (`proof-size`, `7e2dcb7`) | this branch |
|---|---:|---:|---:|
| FRI queries | 50 | 20 | 20 |
| Code rate | 1/4 | 1/128 | 1/16 |
| Proof of work: DEEP point / batching / each fold / queries | none | 16 / 35 / 31 / 35 bits | 20 / 20 / 20 / 20 bits |
| Nonce searches, on average | none | 25 minutes | under a second |
| Commitment digests | 32 B | 26 B | 26 B |
| Top layer of every Merkle tree | 32 nodes | 32 nodes | 32 nodes |
| Soundness, proven | 49.6 bits | 100.0 bits | 59.9 bits |
| Soundness, proven with the 2020 bound | 46.8 bits | 79.6 bits | 58.7 bits |
| Soundness, conjectured (proximity gaps) | 78.9 bits | 86.8 bits | 83.0 bits |
| Soundness, conjectured (toy problem) | 99.8 bits | 102.5 bits | 99.8 bits |
| Seal | 222,668 B | 122,836 B | 109,396 B |
| Witness | 762 items, 227,725 B | 318 items, 108,741 B | 318 items, 97,821 B |
| Script, compressed | 51,483 B | 51,952 B | 51,657 B |
| Spend | 281,308 WU | 161,727 WU | **150,472 WU** |
| Varops | 1,553,766,101 | 1,008,061,627 | 994,365,411 |

**Why these.** The target is RISC Zero's own soundness for the last proof, at the smallest witness and with no
cost to the prover that it would notice: no fewer bits than RISC Zero's parameters on any of the four rows below,
which means 99.8 under the toy-problem conjecture that RISC Zero's own target uses. The queries are most of the
witness. Under that conjecture a query counts for `log2(1/rate)` bits, so a lower rate needs fewer queries: 4 bits
a query at rate 1/16, where RISC Zero's rate 1/4 gives 2. Each halving of the rate also adds seven Merkle
digests, 182 B, to a query's paths and doubles the last proof's domain. A query here is 4,002 witness bytes:
2,470 of Merkle paths, 720 of FRI rows, 716 of trace rows and 96 of DEEP hints. Twenty queries give 80 bits and
the 20-bit proof of work before the queries the other 20.

The other proofs of work are for the other three rows. Every challenge of the protocol has its own error, set
by the size of the field (the degree-4 extension of BabyBear, 124 bits) against the size of the domain, and no
number of queries changes it. A proof of work before a challenge does: it divides that challenge's error by
2^bits, for an 8-byte nonce in the witness. With a proof of work before the queries only, the proximity-gaps row
would be 76.6 bits, below RISC Zero's 78.9. The 20 bits before the DEEP point and before the batching challenge
bring it to 83.0. The 20 bits before each folding challenge add 0.3 bits to the proven row and 1.2 to the row
with the 2020 bound. On the proven row the queries are the limit, at 2 bits each: 59.9 bits, with the batching
challenge next at 66.4. The six searches take 2^20 attempts each on average.

The rest of the witness is 10,544 B of out-of-domain coefficients, 5,824 B of tree tops, the 1,024-byte final
polynomial, 48 B of nonces and 341 B of outputs and control path.

**Soundness.** [`tools/soundness.py`](tools/soundness.py) prints the four soundness rows. It is RISC Zero's own
calculator (`risc0/zkp/src/prove/soundness.rs`) with the queries, the rate and the proofs of work as arguments.
It adds up the errors of the permutation argument, of FRI with its batching of all 179 trace and check columns
into one, and of DEEP-ALI, under four assumptions:

- **Proven:** every bound is a theorem once the hash is modelled as a random oracle; no conjecture about
  Reed–Solomon codes is used. FRI is analysed in the list-decoding regime, with the Johnson parameter `m ≥ 3`
  that gives the most bits (354 here, where the queries are the limit). Every FRI challenge is charged the bound
  on correlated agreement for curves of
  [On Proximity Gaps for Reed–Solomon Codes](https://eccc.weizmann.ac.il/report/2025/169/) (ECCC
  TR25-169, ePrint 2025/2055, a preprint of November 2025; Theorem 4.2 and its weighted form, Corollary 4.4),
  which grows with the domain size. The batching challenge is a curve of degree 178 over the whole domain,
  since RISC Zero batches with powers of one challenge. Each folding challenge is a curve of degree 15 over the
  folded domain.
- **Proven with the 2020 bound:** the same with the bound of
  [ePrint 2020/654](https://eprint.iacr.org/2020/654), which grows with the square of the domain size. This is
  the bound in RISC Zero's calculator.
- **Conjectured, proximity gaps:** Conjecture 8.4 of ePrint 2020/654 and Conjecture 2.3 of DEEP-FRI. The field
  and the domain set this one.
- **Conjectured, toy problem:** ethSTARK's conjecture, which RISC Zero's own target uses: a query counts for
  `log2(1/rate)` bits. The permutation argument caps the total at 102.5.

What the papers state and what is put together here differ, and the proven figure rests on both:

- **Stated:** the bound for a curve of any degree, and that it replaces the 2020 bound in a round-by-round
  analysis of FRI (the 2025 paper, after Corollary 4.4); that a proof of work of `b` bits before a round's
  challenge divides that round's error by 2^b ([ePrint 2024/1161](https://eprint.iacr.org/2024/1161), section
  3.2). Such bits make every attempt cost 2^b hashes; they do not make an attempt less likely to succeed.
- **Put together here:** the sum over this protocol's rounds. No paper carries out the analysis of FRI with
  batching, 16-way folds and a proof of work per round: the theorem of ePrint 2024/1161 covers unbatched FRI
  that folds in two. RISC Zero's calculator charges the curve bound once, for the batching, and the folding
  rounds a smaller term. Charging each folding round the curve bound as well is this repository's choice, the
  more cautious one: with a bound that grows only with the domain size, a folding round is no longer small
  next to the batching round.
- **The constant:** Theorem 4.2 prints the Johnson parameter as twice what the paper's theorem for lines
  (Theorem 1.5) has. The calculator takes it as printed. With the constant of Theorem 1.5 the same parameters
  give the same 59.9 bits.

Three things are outside these figures:

- **The layers below.** The receipt is no stronger than its weakest proof. The segment, lift and join proofs
  have RISC Zero's parameters, and the last proof here has at least their bits on every row, so it is not the
  weakest. The `proof-size` branch shows what a last proof with 100 proven bits costs in Script.
- **The hash.** A 26-byte digest has 104 bits of collision resistance, where RISC Zero's 32 bytes have 128, and
  truncated SHA-256 is only modelled as a random oracle.
- **The calculator.** It is a model of the protocol, not a checked proof of this implementation.

**Prover.** The last proof's domain is 4 times RISC Zero's. The fixture test, which also proves the segments
and the layers below, took 122 seconds on 14 cores, and the build and the test stayed under 5.5 GB of memory.
The six nonce searches take 6.3 million attempts in all on average: a fraction of a second with the patch's
software SHA-256, at 50 million attempts a second.

**Other points on the same curve**, computed with the calculator but not built, at 99.8 bits under the
toy-problem conjecture. A query is about 4,030 WU, and a halving of the rate adds 182 WU to each.

| | Proven | Proximity gaps | Spend, about | Each nonce search |
|---|---:|---:|---:|---:|
| Rate 1/16, 19 queries, 24-bit proofs of work | 61.9 bits | 83.9 bits | 146,400 WU | 2^24 attempts |
| Rate 1/16, 18 queries, 28-bit proofs of work | 63.9 bits | 84.7 bits | 142,400 WU | 2^28 attempts |
| Rate 1/32, 16 queries, 20-bit proofs of work | 59.9 bits | 77.9 bits | 137,300 WU | 2^20 attempts |
| Rate 1/128, 12 queries, 16-bit proofs of work | 57.8 bits | 65.3 bits | 124,800 WU | 2^16 attempts |

A proof of work in place of a query saves weight at the prover's cost: 2^28 attempts take about five seconds
each here. A lower rate saves more, but the last two rows fall below RISC Zero's 78.9 bits on the
proximity-gaps row, and the last proof grows with the domain: at rate 1/128 it needs about 30 GB.

### The same verifier from `gsr build`

The generator also writes its program as a source for gsr-tooling's `gsr build`
([`verifier/program.py`](verifier/program.py)). The source lists every operation with the values it reads and
makes. The hand-written field and hash code stays as single operations, and the query body is a `sub` that the
main code calls 20 times. `gsr build` then does the rest itself: it chooses the stack code around those
operations, compresses the leaf and verifies it. Every row below was verified, metered and mined:

| | Script | Spend | Varops |
|---|---:|---:|---:|
| This generator, `gsr compress` | 51,657 B | **150,472 WU** | 994,365,411 |
| `gsr build` (shared sub, the default) | 63,950 B | 162,765 WU | 987,566,895 |
| `gsr build --subs placed` | 68,502 B | 167,319 WU | 942,664,553 |

- **Unrolled size:** the tool's unrolled script is smaller, 2,222,085 B against 2,287,547 B.
- **Compression:** its stack code varies more from one place to the next, so it compresses to 12,293 B more.
- **Varops:** the spend uses 66% of its varops budget, so its weight is set by its bytes. The placed calls save
  varops, but that does not lower the weight.
- **Build time:** a build took a little over five minutes here.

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
- **Six proofs of work.** The seal gives an 8-byte nonce before each of these is drawn: the out-of-domain (DEEP)
  point, the FRI batching challenge, the three FRI folding challenges and the queries. The nonce is mixed into
  the transcript, and the low 20 bits of the next two transcript words must be zero.
- **20 FRI queries.** Query positions come from the transcript words after the last proof of work. Each query checks
  four trace rows and three FRI layers against their Merkle commitments, combines the rows into the DEEP-ALI value,
  folds three rounds by 16, and evaluates the degree-64 final polynomial. An FRI row comes without the element
  the query reads: the script puts in the value it computed, so the row's Merkle check also checks that value.
- **Exact consumption.** Every witness item has a fixed size. The script ends with exactly one `1` on the stack.

**Hard-coded:** the recursion circuit (`RECURSION:rev1v1`, its 643 taps and constraint program from
`fixtures/circuit.json`), `po2` 18, the FRI parameters (20 queries, inverse rate 16, the four proof-of-work sizes,
fold 16, final degree 64, 32-node tree tops), the `sha-256-padded-t26` hash suite, and the statement: control ID,
control root, inner control root and claim digest. In RISC Zero the claim digest commits to the guest's image ID,
its journal, its exit code and its assumptions; the script takes it from `receipt.json` as given. Proving another
statement needs a regenerated script. [Proof parameters](#proof-parameters) gives the security these parameters
have.

**Witness:** 97,821 B. The seal is 95,692 B of it, without the zero tails of its digests and without the 60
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
   commitments, then draws the mix values, `poly_mix` and the out-of-domain point `z`. It checks the control-ID path
   and evaluates the constraint program. It then precomputes everything the queries share: powers of the FRI mix,
   combined coefficients, DEEP denominators, FRI round mixes and the final polynomial. It checks each proof of work
   right before the challenge it guards. Last, it cuts the 20 query positions from the transcript. The queries read
   the shared values where setup left them, so every query sees the same fixed block.
2. **Queries** (`Gen.query_body`). The 9,536-byte query body is declared once as a macro. It is called 20 times,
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
combination, as in `merkle:data` or `deep:2`. There are 70 labels. Tests can disable labelled checks to show
which one rejects a bad witness; the verifier disables none.

The generator makes two passes. The first counts how often each value is read. The second turns each value's last
read into a `ROLL`. Without the second pass, the plain script would be 136,924 B and weigh 246,701 WU.

[`verifier/reference.py`](verifier/reference.py) is a pure-Python port of RISC Zero's verifier. It is the
specification the generator follows, and it computes the DEEP hints. The script is stricter in three places: it
accepts only `po2` 18, only a one-byte control index with exactly eight path digests, and only an out-of-domain
point whose fourth power is outside the base field (the chance that an honest proof fails this is negligible).

### Opcodes beyond BIP 440/441

The verifier needs one feature beyond BIP 440 and BIP 441: **reusable macros** (`OP_MACRO` 0xd0 declarations and
`OP_CALLMACRO` 0xd1 references, from the GSR reusable-macros draft). The plain script declares 28 macros: the query
body, routines for extension multiplication, canonical form, Barrett reduction, subtraction (two bounds), moving four
words into lanes (three strides) and splitting packed tap values, and the 18 constants of the tap evaluation.
Unrolled, the script is 2.30 MB, 21 times the plain script, so it cannot fit in a standard transaction without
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

- every witness item padded with a zero byte (`size:<item>`, 33 checks), plus control index 256 and a truncated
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
  (`constraint`); a change to an FRI commitment or to the final polynomial fails the next proof of work
  (`pow:fold0`, `pow:query`);
- each of the six nonces replaced by one the test searches for, which is good for 19 bits where the proof of
  work asks for 20 (`pow:<nonce>`, 6);
- another statement: the claim digest, its last byte, the inner control root and its last word (`outputs`); the
  control root (`control path`);
- the control-ID inclusion proof: a path digest and the index (`control path`).

The reference verifier must reject every seal, statement and inclusion-proof case. Each single-check script must
accept the valid witness. A missing item must fail on an empty stack and an extra item on the final one-item rule. A
nonzero digest tail, which the witness leaves out, must be rejected by the reference verifier and the witness
builder in the seal, and by the generator in the statement. No case targets `z4`: no change to the proof moves the
out-of-domain point into the base field. One more test runs each proof of work's instructions alone on a pool
with a single bit set: every bit the proof of work asks for must fail, and the first bit above them must pass.

Cases for the pinned statement run against the plain script and, after `tools/run.py`, against the compressed one;
the other-statement cases and the single-check scripts are plain only.

The meter ([`tools/meter.cpp`](tools/meter.cpp)) exists only because Core does not report stack peaks. It compiles
the node's own `interpreter.cpp` with two observational hooks: one counts `OP_SHA256`, one records peaks before
Core's size check. Its weight, budget and varops match `bitcoin-util evalscript` and `decoderawtransaction`.

### Regenerating the fixture

The pinned receipt was produced with [`prover/risc0-v3.0.6.patch`](prover/risc0-v3.0.6.patch), which is the source
repository's two patches to RISC Zero v3.0.6 cut down to what the fixture needs. It adds:

- the `sha-256-padded-t26` hash suite;
- FRI parameters that can be set for one proof (queries, rate, tree top size, four proof-of-work sizes), where
  RISC Zero has constants; the defaults are RISC Zero's values. They are one setting for the whole process and
  are not part of the receipt or the transcript: the patched native verifier checks a proof against whatever
  its process has set, so a caller must set the parameters it means to accept. The Script has them as constants;
- the proofs of work in the prover and verifier, and a bound on `po2` that keeps the larger domain within
  BabyBear's roots of unity;
- an ignored test, `gsr_fixture`, that proves the busy loop, re-proves it under the new suite and parameters,
  verifies it natively, checks that RISC Zero's parameters reject it, and writes `receipt.json` and `seal.bin`;
- a `RISC0_SKIP_METAL` switch to skip Metal kernels on hosts without Apple's Metal toolchain; local builds here
  need it.

The guest needs the RISC Zero toolchain (`rzup`). The build takes about 12 minutes. The fixture test takes about
two minutes on 14 cores and stays under 6 GB of memory. The build downloads
`recursion_zkr.zip`; if the download fails, set
`RECURSION_SRC_PATH` to a copy with SHA-256 `744b999f0a35b3c86753311c7efb2a0054be21727095cf105af6ee7d3f4d8849`.

A regenerated receipt has the same control ID, control root, inner control root, post state and witness item
sizes. The guest's image ID (`claim.pre`) depends on how the guest ELF was built, and the guest links the patched
`risc0-zkp`, so the claim digest and the seal can differ from the pinned ones. The generator reads the statement
from `receipt.json`, so the runner and tests work on a regenerated fixture unchanged.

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
            extract_circuit.py, soundness.py (the soundness figures)
tests/      test_verifier.py
prover/     risc0-v3.0.6.patch
reports/    measured runs: plain.json, compress.json, gsr-build.json, gsr-build-placed.json
zisk/       a separate verifier, for ZisK's last proof at 128 proven bits (see zisk/README.md)
wrapper/    research: ZisK's last proof replaced by two steps, 53,701 WU at 100 bits (see wrapper/README.md)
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

The proof parameters changed these things in the script, which is 174 B larger compressed than on `main`:

- **Proofs of work**: for each of the six nonces, one size check, one transcript mix and one masked comparison
  of the transcript pool.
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
- **RISC Zero patch.** Upstream's two patches (1,323 lines, and 883 for the parameters) became one of 1,027. It
  keeps the truncated padded suite, the FRI parameters, the proof of work and one fixture test, and adds the
  `RISC0_SKIP_METAL` switch. It drops the trace instrumentation, operation counters, covenant guest, native-oracle
  test and the `identity_sha256_padded` host API.
- **Research notes** (`gsr-opcodes.md`, `next-verifiers.md`, sizing and measurement notes) are not needed to run or
  read the verifier.

## Review suggestions not taken

Five rounds of independent correctness and minimalism reviews ran on `main`. The changes made after the fifth
round (constraint steps on demand, two subtraction macros, no constant pool, the new bounds and the blocked final
polynomial) pass the tests but were not reviewed again. Rounds six to nine reviewed the changes of proof
parameters: six and seven a rate-1/16 proof with one 28-bit proof of work, before the queries, eight and nine
the rate-1/128 proof of `proof-size`. What the ninth led to (a native verifier that rejects a proof of work
under another hash suite, the tests of the proof-of-work checks in the reference and in the script, and
corrections to this README) passes the tests but was not reviewed again. This branch's parameters, the
rate-1/16 proof with `proof-size`'s six proofs of work at 20 bits each, were not reviewed either.
The suggestions below were left out on purpose. Savings were measured on the version under review at the time.

- **Horner-form constraint evaluation with an inverse hint.** It saves about 1 kB of compressed script and 14
  million varops, but adds a setup item and a second identity to check.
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
- **Nonces of 5 bytes instead of 8, and shorter mask checks.** Measured at 18 WU and 4 WU. The nonce's dropped
  bytes would need a rule in the witness builder, the reference and the patch, as the digest tails have.
- **25-byte digests.** Estimated at 2,550 WU at rate 1/128. They leave 100 bits of collision resistance, no more
  than the target, and need another hash suite in the patch.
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
