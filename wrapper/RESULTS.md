# A two-step wrapper for ZisK's last proof

Measured 2026-12-28 on ZisK's real proof. Weights in WU. Security is the smallest error term in bits
(`SECURITY.md`). Code, commands and limits: `README.md`; the settlement's commands: `zisk-guest/settle.py`.

## Result

ZisK's real last-stage proof, taken through both steps, is accepted by the pinned node inside the transaction
that spends it.

| Verifier in GSR Script | Weight | Proven bits |
|---|---:|---:|
| RISC Zero's last proof at its stock parameters (`main`) | 281,308 | 49.6 |
| RISC Zero's last proof at 100 proven bits (`proof-size`) | 161,727 | 100.0 |
| ZisK's last stage checked directly (`zisk-sha256`) | 266,853–294,663 | 128, ZisK's own |
| **Two steps, 100 bits** | **53,701** | **100.0** |
| Two steps, 128 bits | 74,546 | 128.0 |

- **A third of RISC Zero's weight at the same proven bits,** and a fifth of its stock verifier. The proven bits
  of every row are those of the last proof that Script checks; what each zkVM proved below it is taken as given.
- **100 bits is the target.** With the proximity bound that is checked in Lean the two steps stand at 100.0 and
  115.0 bits; RISC Zero's rows at 46.8 and 79.6 with the bound of 2020 (`tools/soundness.py` on branch
  `proof-size`).
- **Measured, not modelled:** script 12,450 B and witness 40,755 B in 46 items at 100 bits; 12,614 B and
  61,436 B at 128.
- **Varops nearly bind at 100 bits:** 522.3M of the 536.5M funded (97%); 647.1M of 745.0M at 128 (87%). A
  multiproof's size varies with the query indices, and each digest fewer funds 250,000 varops less. This proof's
  multiproofs hold 204 digests; the spend stays funded down to 147, counting no saving in work, and the fewest
  in 20,000 draws of the indices is 177 (`size.py`).
- **22 changed proofs are rejected** at each setting: values, zerocheck messages, public values, constants, and
  every part of the opening.
- **The prover pays for the size:** grinding is about a minute on a GPU and most of its time without one, see
  below.
- **The bridge settlement on regtest was mined with the earlier verifier** (70,994 WU at 100 bits), see below.

## What changed for size (2026-12-28)

| Change | 100 bits | 128 bits |
|---|---:|---:|
| The verifier of 2026-12-27 | 70,994 | 97,173 |
| Last proof at blowup 2¹², with grinding; 25-byte digests | 55,146 | |
| Nonces of 5 bytes, not 8; ZisK's output words in 4 bytes, not 8 | 54,911 | |
| Merkle caps replaced by a multiproof over each round's top 9 to 13 levels | 53,710 | 74,555 |
| Two checks the Script no longer needs (the eighth review) | **53,701** | **74,546** |

The higher blowup makes each query worth more, and grinding lets fewer queries reach the bits: (21,14,11,9)
queries became (11,9,7,6).

## How it works

1. **The big step** proves ZisK's last stage again from ZisK's own trace: 2¹⁸ rows, 207 columns in three tables,
   the same constraint. A zerocheck, a batching sumcheck and one WHIR opening over Goldilocks³ with Poseidon2
   trees, blowup 2². Script never sees this proof, so its 100+ queries cost nothing on chain.
2. **Its verifier is one fixed program** of 11,116 rows for a small machine: a row is one Poseidon2 permutation
   of the transcript plus one field operation. Only the Merkle queries are outside the program.
3. **The last circuit** repeats that run and the queries: 128 columns, 2¹⁵ rows, one permutation a row. Its proof
   is a zerocheck and one WHIR opening with a single SHA-256 tree at blowup 2¹².
4. **The Script** checks the last proof: the transcript and its proofs of work, the zerocheck, the constraints at
   one point, and the opening. The program's digest and the constants' commitment are fixed in it.

Parameters at 100 bits: the big step folds (5,3,3,3,3,3,3) with (103,34,26,21,17,15,13) queries and no grinding;
the last proof folds (5,4,4,3) with (11,9,7,6) queries, 28 bits of grinding after each of its 16 folding
messages and 35, 29, 34 and 35 before each round's queries, and 25-byte digests. At 128 bits: (130,43,33,26,22,
19,17), then (16,12,10,9) queries with 28 and 33, 33, 34, 30 bits, and 32-byte digests.

## Where the weight is (100 bits)

| Part | Bytes |
|---|---:|
| The opening's leaves | 10,112 |
| Its Merkle paths and multiproofs | 20,275 |
| Its sumcheck messages, nonces, final polynomial and roots | 2,864 |
| The circuit's values at the point | 3,024 |
| Its zerocheck | 2,520 |
| Constants: public values, the big step's roots and challenges | 1,960 |
| Script | 12,450 |
| The transaction around them | 496 |

- **The opening is 62%, its paths alone 38%.** Their digests are as short as 100 bits of collision resistance
  allows.
- **The circuit costs the verifier about 1,600 multiplications,** fewer than the opening.

## Grinding against weight (100 bits)

Every row holds 100 proven bits with the bound checked in Lean. Only the chosen row is measured; the others add
the model's difference in the opening to it (`security.py search 100 8 0 0` and so on).

| Grinding: each folding message, then each round's queries | Blowup | Queries | Weight | Grinding, 4 CPU threads / GPU |
|---|---:|---|---:|---:|
| none | 2⁸ | (26,17,14,12) | 77,867 | none |
| 20, then 20 bits | 2¹² | (14,11,9,8) | 61,464 | under 1 s |
| 28, then 30 bits | 2¹² | (12,9,8,7) | 56,261 | 66 s / 5 s |
| **28, then 35, 29, 34, 35 bits** | 2¹² | (11,9,7,6) | **53,701** | 693 s / 57 s |
| 28, then 35, 37, 34, 35 bits | 2¹² | (11,8,7,6) | 52,725 | 1,740 s / 143 s |

- **Grinding adds no assumption** (`SECURITY.md`, lemma 4); what its bits are is in `README.md`, Security.
- **The times are expectations.** One search's time varies like an exponential: one 35-bit search in twenty
  takes three times the mean.
- **The GPU is the M4 Pro's own,** through `prover/gpu/grind.swift`: 1.6 billion SHA-256 a second against 131
  million on 4 CPU threads. It finds the nonces the CPU finds, so the proof is the same.
- **The next step was not taken:** a query fewer in the second round costs two and a half times the grinding.
  Each query after that costs hours.

## Prover

On an Apple M4 Pro, at 100 bits.

| Part | Time |
|---|---:|
| ZisK's proof up to its last stage, 14 cores (not counted below) | 461–482 s |
| The big step, 4 threads | 61 s |
| The last proof without its grinding, 4 threads | about 5 min |
| The last proof's grinding, expected: GPU / 4 CPU threads | 57 s / 693 s |

- **Measured here** on 3 threads, the last proof with its grinding took 392 s at 100 bits with the GPU, about
  58 s of it grinding, and gave the proof that the CPU's search had given in 1,406 s. At 128 bits, whose grinding
  is expected to take 303 s on 4 threads, it took 549 s without the GPU.
- **Not counted:** ZisK's own trace building (10 s on 14 cores) and a second run of ZisK's wrap (10 s) that an
  integrated prover would not need.

## In the bridge's settlement (`slot.py`)

gsr-bridge takes any verifier that finds SHA-256(pi) above its proof items, pi being the program's 32-byte public
output. The verifier has that form: it fixes ZisK's program key, takes the output words from the proof's public
values and compares their SHA-256 with the hash on the stack.

| Empty settlement of the rollup | WU |
|---|---:|
| RISC Zero verifier (today, at its stock parameters) | 284,843 |
| ZisK two-step verifier, 100 bits | 56,601 |
| ZisK two-step verifier, 128 bits | 77,446 |

- **Checked on the node:** ZisK's real proof is accepted for the hash of its own output, alone and spliced as
  the settle leaf splices a verifier; another hash or output is refused, and the packed witness cannot express
  another key, a word above 32 bits or a nonzero later word.
- **Checked in the bridge's settle leaf:** built by the bridge's own code around the verifier, the leaf runs
  through the settlement's checks to the comparison of the proof's output with pi and stops there, because the
  proof is of Fibonacci.

### A real settlement on regtest (`zisk-guest/settle.py`)

The rollup's program runs as a ZisK guest unchanged: five lines around its `journal` function, with the stock
hash and signature crates. One batch (two deposits, a transfer, a withdrawal that pays out) was proved by ZisK,
wrapped by the two steps, and its settlement mined under standard policy on a fresh bridge instance whose settle
leaves hold the verifier. This was the verifier of 2026-12-27, at 70,994 WU: a new one changes the bridge's
leaves and so its id, which the guest's output holds, and needs a new ZisK proof. That was not run again.

| The same batch, settled | ZisK two-step, 100 bits | RISC Zero (today) |
|---|---:|---:|
| Settlement transaction (WU) | 76,317 | 286,799 |
| Varops used / funded | 627M / 759M | 1,565M / 2,864M |
| Program steps | 2,568,712 | 679,022 cycles |
| Proving, wall clock (s) | 589 | 375 |

- **Proving is slower, not faster:** ZisK takes 461 s and the two steps took 123 s then, before the grinding.
  ZisK's time is nearly all fixed cost: Fibonacci(90) took 482 s. The guest uses no ZisK precompiles.
- **Bound to the batch:** the same proof with a settlement of another transition (another beneficiary) is
  refused by the node. Changing one byte in any one of the proof items makes the leaf fail (`settle.py tamper`).
- **Checked off chain:** the guest's output in ZisK's emulator equals pi from the rollup's ledger, and the tree
  rebuilt from chain data has the settlement's root.
- **Not run:** the two exit leaves (`settle_forced`, `settle_any`); they hold the same verifier.
- **Growth with the batch (`growth.py`):** the proof is constant. A transfer adds 48 WU of data for each account
  it changes for the first time in the batch, so 96 WU at most, about 3,000 varops, and 1.19M guest steps (its
  signature check with the stock crates).

## Not done

- **The settlement with this verifier.** It needs a new ZisK proof of the batch; the exit settlements were not
  run either.
- **A reviewed security proof.** `SECURITY.md` writes the argument and counts every term. Nobody outside this
  project has checked it.
- **One prover.** The big step reads tables that a patched ZisK writes. The GPU's search is for Apple's Metal
  only.

## Not recommended for now

- **Binary fields and `OP_CLMUL`:** the small sizes come from a bound proven for one entry's own parameters.
- **Beyond-Johnson bounds for Goldilocks:** DKT26 saves 5–10% of queries. It can be added later as a parameter
  change.
- **Beyond-Johnson bounds on random points,** as in recursion.fast's entries: certificates in that style for this
  proof's rounds at blowup 2⁸ pass a check in exact arithmetic, for 2 to 6 bits more per query. But evaluating
  on random points costs 19–47 times an FFT's work per value, the Lean check was not redone, and no analysis of
  the folding exists for that range.
- **Pairing wrappers:** much smaller, but they need a trusted setup.
