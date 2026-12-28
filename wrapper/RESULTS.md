# A two-step wrapper for ZisK's last proof

Measured 2026-12-27, and again on 2026-12-28 after the last review's fixes; replaces the estimates of 2026-12-22
and 2026-12-26. Weights in WU. Security is the
smallest error term in bits (`SECURITY.md`: Johnson bound, three assumptions). Code and limits: `README.md`.

## Result

ZisK's real last-stage proof, taken through both steps, is accepted by the pinned node inside the transaction
that spends it.

| Verifier in GSR Script | 100 bits | 128 bits |
|---|---:|---:|
| ZisK's last stage checked directly (`zisk-sha256`) | not built | 266,853–294,663 |
| **Two steps** | **71,063** | **97,173** |

- **Measured, not modelled:** script 12,239 B and witness 58,332 B at 100 bits; 12,305 B and 84,376 B at 128.
- **Varops don't bind:** 618.6M of 710.1M funded at 100 bits (87%), 748.0M of 971.2M at 128 (77%).
- **19 changed proofs are rejected** at each setting: values, zerocheck messages, public values, constants, and
  every part of the opening.
- **The estimate held:** 72,697 and 97,717 WU were predicted before anything was built.
- **The prover gets slower,** see below. That is the cost of the smaller proof.
- **A real bridge settlement is mined on regtest** with a ZisK proof of the rollup's program: 76,317 WU against
  286,799 WU with RISC Zero, see below.

## How it works

1. **The big step** proves ZisK's last stage again from ZisK's own trace: 2¹⁸ rows, 207 columns in three tables,
   the same constraint. A zerocheck, a batching sumcheck and one WHIR opening over Goldilocks³ with Poseidon2
   trees, blowup 2². Script never sees this proof, so its 100+ queries cost nothing on chain.
2. **Its verifier is one fixed program** of 11,116 rows for a small machine: a row is one Poseidon2 permutation
   of the transcript plus one field operation. Only the Merkle queries are outside the program.
3. **The last circuit** repeats that run and the queries: 128 columns, 2¹⁵ rows, one permutation a row. Its proof
   is a zerocheck and one WHIR opening with a single SHA-256 tree at blowup 2⁸.
4. **The Script** checks the last proof: the transcript, the zerocheck, the constraints at one point, and the
   opening. The program's digest and the constants' commitment are fixed in it.

Parameters at 100 bits: the big step folds (5,3,3,3,3,3,3) with (102,34,26,21,17,15,13) queries and no grinding;
the last proof folds (5,4,4,3) with (21,14,11,9) queries, 20-bit grinding and 26-byte digests. At 128 bits:
(130,43,33,26,22,19,17), then (28,19,15,13) with 32-byte digests.

## Where the weight is (100 bits)

| Part | Bytes |
|---|---:|
| The opening: leaves, paths, sumcheck, nonces | 50,572 |
| The circuit's values at the point | 3,024 |
| Its zerocheck | 2,520 |
| Constants: public values, the big step's roots and challenges | 2,216 |
| Script | 12,239 |
| The transaction around them | 492 |

- **The opening is 71%.** A second tree would have cost about 15,000 WU more; the lookups avoid it by taking
  their challenges from the big step's transcript.
- **The circuit costs the verifier about 1,600 multiplications,** fewer than the opening.
- **The big step's blowup does not matter:** 2³ gives 71,132 WU and nearly doubles its proving time.

## Prover

Seconds on a 14-core Apple M4 Pro with the big step at blowup 2²; 100 and 128 bits take the same within 2 s.
ZisK's last stage, which the two steps replace, takes 42 s here.

| Last proof's blowup | 100 bits | 128 bits | Last proof | Both steps |
|---|---:|---:|---:|---:|
| 2⁸ | 71,063 | 97,173 | 44 s | 99 s |
| 2⁷ | 73,625 | 99,374 | 21 s | 76 s |
| 2⁶ | 78,209 | 105,328 | 11 s | 66 s |
| 2⁵ | 82,313 | 113,195 | 5 s | 60 s |

The three lower rows and all times are from 2026-12-27; their weights include the 24 and 23 B that the last
review's fixes added to the Script and were not measured again.

- **Both steps** is ZisK's own trace building (10 s), the big step (33 s), the last circuit's trace (12 s, still
  in Python) and the last proof.
- **The big step's 33 s:** two commitments 9.7 s, zerocheck 7.2 s, batching 0.9 s, opening 15.1 s.
- **Slower in every row:** 1.4 to 2.4 times ZisK's last stage, which is 18 to 57 s more on a 9-minute proof.
- **2⁶ is the balanced row:** 7,100 WU more than 2⁸ for 33 s less.
- **Not counted:** a second run of ZisK's wrap (10 s) that an integrated prover would not need, and the
  one-time commitment to the constants (5 s).

## In the bridge's settlement (`slot.py`)

gsr-bridge takes any verifier that finds SHA-256(pi) above its proof items, pi being the program's 32-byte public
output. The verifier now has that form: it fixes ZisK's program key, takes the output words from the proof's
public values and compares their SHA-256 with the hash on the stack. That costs 171 B of Script.

| Empty settlement of the rollup | WU |
|---|---:|
| RISC Zero verifier (today, at its stock parameters) | 284,843 |
| ZisK two-step verifier, 100 bits | 74,361 |
| ZisK two-step verifier, 128 bits | 100,472 |

- **Checked on the node:** ZisK's real proof is accepted for the hash of its own output, alone and spliced as
  the settle leaf splices a verifier; another hash, output, key or a nonzero later word is refused.
- **Checked in the bridge's settle leaf:** built by the bridge's own code around the verifier, the leaf runs
  through the settlement's checks to the comparison of the proof's output with pi and stops there, because the
  proof is of Fibonacci.
- **Varops fit:** the verifier needs 619M and the settlement 7M of the 741M that 74,361 WU fund.

### A real settlement on regtest (`zisk-guest/settle.py`)

The rollup's program runs as a ZisK guest unchanged: five lines around its `journal` function, with the stock
hash and signature crates. One batch (two deposits, a transfer, a withdrawal that pays out) was proved by ZisK,
wrapped by the two steps, and its settlement mined under standard policy on a fresh bridge instance whose settle
leaves hold this verifier.

| The same batch, settled | ZisK two-step, 100 bits | RISC Zero (today) |
|---|---:|---:|
| Settlement transaction (WU) | 76,317 | 286,799 |
| Varops used / funded | 627M / 759M | 1,565M / 2,864M |
| Program steps | 2,568,712 | 679,022 cycles |
| Proving, wall clock (s) | 589 | 375 |

- **Proving is slower, not faster:** ZisK takes 461 s and the two steps 123 s (two runs of ZisK's wrap, the
  big step, the last circuit's trace and proof). ZisK's time is nearly all fixed cost: Fibonacci(90) took 482 s.
  The guest uses no ZisK precompiles. These times are from 2026-12-27. The run of 2026-12-28, after the fixes,
  shared the machine with other jobs and took 1,215 s and 321 s.
- **Bound to the batch:** the same proof with a settlement of another transition (another beneficiary) is
  refused by the node. Changing one byte in any one of the 42 proof items makes the leaf fail (`settle.py tamper`).
- **Checked off chain:** the guest's output in ZisK's emulator equals pi from the rollup's ledger, and the tree
  rebuilt from chain data has the settlement's root.
- **Not run:** the two exit leaves (`settle_forced`, `settle_any`); they hold the same verifier.
- **Growth with the batch (`growth.py`):** the proof is constant. A transfer adds 48 WU of data for each account
  it changes for the first time in the batch, so 96 WU at most, about 3,000 varops, and 1.19M guest steps (its
  signature check with the stock crates).

## What the review changed

The final review found two soundness breaks in the last circuit and one smaller gap. All are fixed, covered by
tests, and re-checked by the reviewer.

- **Constants chosen after their challenge.** The circuit compares the prover's constants with the machine's
  cells at one challenge. The prover could pick constants after seeing it, and so claim other public values.
  The machine now absorbs a digest of the constants before that challenge, and the Script computes the digest.
- **Constant rows fed the lookups.** Cells that no instruction word fixes entered the lookup's sum, open to a
  search of 2³⁷–2⁴⁰ steps by the reviewer's estimate. They are now zero.
- **Rows that take no input** absorbed a free value into the transcript. It is now zero.

The fixes cost 63 B of Script.

A sixth review, of the security argument, found one more break and two smaller gaps (`README.md`, Review): the
register's first value, the last row's input and a constant row's cell number were free. All three are now
zero. That cost 24 B of Script, and every weight above was measured again.

## Not done

- **The exit settlements.** One operator settlement is mined on regtest; the two exit leaves were not run.
- **A reviewed security proof.** `SECURITY.md` writes the argument and counts every term: 101.0 and 128.0 bits,
  or 99.7 and 115.0 with the proximity bound that is machine checked. Nobody outside this project has checked
  it.
- **One prover.** The big step reads tables that a patched ZisK writes.
- **The size ideas of the fourth review** (a multiproof, a larger final polynomial, shorter nonces): 1,600–8,700
  WU on the earlier verifier, at up to 95% of the funded varops. To redo on this one.

## Not recommended for now

- **Binary fields and `OP_CLMUL`:** the small sizes come from a bound proven for one entry's own parameters.
- **Beyond-Johnson bounds for Goldilocks:** DKT26 saves 5–10% of queries. It can be added later as a parameter change.
- **Pairing wrappers:** much smaller, but they need a trusted setup.

## Reproduce

```bash
cd wrapper/prover && cargo build --release --offline
```

```bash
cd wrapper/big-step && python3 -B bigstep.py && python3 -B fastbig.py
```

```bash
cd wrapper/last-circuit && python3 -B test.py
```

```bash
cd wrapper/last-circuit && python3 -B measure.py
```

```bash
cd wrapper/last-circuit && python3 -B measure.py 5 6 7
```

```bash
cd wrapper/last-circuit && python3 -B size.py
```

```bash
cd wrapper/last-circuit && python3 -B slot.py
```

The settlement, in `wrapper/zisk-guest` (needs ZisK's full proving key, 98 GB on disk): `cargo-zisk build --release`,
then `python3 -B settle.py` with `key`, `prepare`, `prove` and `finish` in turn.
