# ZisK's last proof in two steps

A proof of ZisK's last stage, verified by a GSR Script (Tapleaf 0xC2) on the pinned node. Two steps replace ZisK's
own last proof: a big one that Script never sees, and a small one that verifies the big one's verifier. Results
and design are in `RESULTS.md`.

| Where | File | What it holds |
|---|---|---|
| `big-step/` | `vm.py` | The machine whose run is the big step's transcript, one Poseidon2 permutation a row |
| | `bigstep.py` | The big step: zerocheck, batching, one WHIR opening of three Poseidon2 trees; its verifier as a program |
| | `zisk.py` | ZisK's last stage as that constraint system, proved from ZisK's own trace |
| | `fastbig.py` | Drives the Rust prover for the big step |
| | `proofman-dump.patch` | Makes ZisK's prover write its last stage's tables |
| `last-circuit/` | `gl.py` | Goldilocks, its cubic extension, Poseidon2 (width 8) and its constraints |
| | `whir.py` | The WHIR opening: prover, verifier, a Poseidon2 suite and a SHA-256 suite |
| | `circuit.py` | The rows, public columns and constraints that repeat the big step's verifier, and the witness |
| | `argument.py` | The proof of that trace: a zerocheck, then one WHIR opening with a SHA-256 tree |
| | `fast.py` | Drives the Rust prover for the last proof |
| | `scriptgen.py` | The last proof's whole verifier as a source for `gsr build` |
| | `test.py` | The circuit's checks, 75 s |
| | `measure.py` | Proves ZisK's proof through both steps and spends it on the node, 16 min from nothing |
| | `size.py` | The layout at the real size and the verifier's multiplications |
| | `slot.py` | The verifier in gsr-bridge's verifier slot: bound to the program's output, in the settle leaf |
| `prover/` | Rust, 990 lines | Both provers, and the permutation as a library for the Python trace. Their proofs equal the Python ones byte for byte |
| `zisk-guest/` | `src/main.rs` | The rollup's program (gsr-rollup) as a ZisK guest; `native/` runs it on the host |
| | `settle.py` | A settlement of the rollup on regtest with a ZisK proof and this verifier in the settle leaves |
| | `growth.py` | How the settlement and the guest's steps grow with the transfers in a batch |
| `script-primitives/` | `whir_model.py`, `last_stage.py` | The security and weight model that picks each opening's parameters |
| | `kernels.py`, `estimate.py`, `wrapper.py` | The earlier study of Script kernels and wrapper sizes, see its README |
| `.` | `security.py`, `SECURITY.md` | Every soundness term of the two steps for the parameters used, and the argument behind them |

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

`measure.py 5 6 7` proves the last step at lower blowups instead. `zisk.py` and `measure.py` need ZisK's proving
key and its build with the patches applied (`zisk/README.md`, and `big-step/proofman-dump.patch` on pil2-proofman),
both under this repository's `build/`; `measure.py` also needs the node and the `gsr` CLI from `tools/build.sh`.
Builds and proofs are kept in `last-circuit/build/`.

## Limits

- **The two steps add proving time:** 61 s for the big step and 17 s for the last proof with 4 threads on an
  Apple M4 Pro, on top of ZisK's own proof. Not compared with ZisK's last stage at the same thread count.
  `RESULTS.md` has the breakdown.
- **Not one prover.** The big step proves the tables that a patched ZisK writes, and runs ZisK's wrap a second
  time to get stage 2 for its own challenges.
- **Public values are an input,** except in the slot form (`scriptgen.source(..., slot=)`), which fixes the
  program's key, checks that the 64 output words fit 32 bits, and compares the output's SHA-256 with its input.
- **One bridge settlement is verified.** `zisk-guest/settle.py` proves a batch of the rollup's program with
  ZisK and mines its settlement on regtest: 76,317 WU against 286,799 WU with RISC Zero, proved in 589 s
  against 375 s. The two exit leaves were not run. See `RESULTS.md`.
- **The security argument is written, not reviewed by cryptographers** (`SECURITY.md`, `security.py`). Its
  smallest error term at the 100-bit setting, the target, is 101.0 bits, and 100.4 with the one proximity bound
  that is machine checked; at 128 bits, 128.0 and 115.0. It models Poseidon2 as a random permutation, also inside the circuit, takes the code's correctness
  from tests and review, and takes ZisK's own soundness as given.
- **Poseidon2 of width 8** is the reference instance for Goldilocks, which has no known-answer test. A Merkle
  node is a truncated permutation, as in Plonky3.
- **A query's index is not read exactly.** The circuit splits the permutation's output as a number below 2⁶⁴,
  the verifier as one below p. A prover gains a factor of at most 1 + queries · 2⁻³².
- **Free cells without effect.** A constant's row leaves four bits unconstrained. No constraint or sum reads
  them there.
- **The witness is made in Python,** 1 s with the permutation from the prover's library and 12 s without. The
  Python provers are references for small systems only.
- **Sibling checkouts:** `slot.py` and `zisk-guest` expect gsr-rollup (with its gsr-bridge submodule) beside this
  repository, and on macOS the `DYLD_LIBRARY_PATH` that gsr-bridge's README sets for its consensus runner.

## Review

Seven rounds of independent review. The first three were on the toy this directory began as, the fourth on the
opening's size, the fifth on the finished system (one reviewer each for the circuit's soundness, the big step's
soundness, and minimalism), the sixth on the security argument, the seventh on the faster provers.

- **Round 5 found two breaks in the circuit and one smaller gap, now fixed and re-checked by the same reviewer.**
  - *The constants were not bound.* One comparison at a challenge tied the prover's constants to the machine's
    cells, but the prover chose them after the challenge. The machine now absorbs their digest first.
  - *A constant's row could feed the lookups.* Its multiplicity and read flag are now zero.
  - *Rows without input absorbed a free value.* It is now zero.
- **Round 6, on the security argument, found one more break in the circuit and two smaller gaps, now fixed.**
  Each showed when lemma 7 of `SECURITY.md` had to be written out.
  - *The register's first value was free.* No row absorbs it, so a prover could choose it after the lookups'
    challenges, and one row that multiplies by it could bring the lookups' sum to zero whatever the other rows
    read. By the reviewer's analysis the lookups then bound nothing; no forged proof was built. It is now zero.
  - *The last row was chosen after the first lookup challenge.* No attack was found, but the error could not be
    bounded below 2⁻¹²⁷. The row now absorbs zero, and the bound is 2⁻¹⁷⁴.
  - *A constant's row named a free cell,* which left 6⁶ more values of the second challenge with a free step.
    It now names none.
  - *In the argument:* the constants' digest has 192 bits, which needs a count of multicollisions; a tree node
    is a truncated permutation, which collides under the inverse permutation, so binding needs the leaves'
    sponges (lemma 8); and the model mixed Poseidon2's equations with a random permutation (now two parts).
- **Round 7, on the faster provers (correctness and minimalism): no proof differs.** The reviewer compared old
  and new on 1,850 parameter sets of the commitment and 230,000 permutations. Taken: table words that are not
  field elements are refused; the library reduces its inputs and is compared with the Python permutation at
  every import; all `unsafe` but one byte view and a C build dependency went.
- **The big step:** no break. Taken: the constants' commitment is checked against the key's file, and the
  fixture's operands are asserted.
- **Minimalism:** the Python provers share one zerocheck, verifier and script generator share one replay, the
  tests share one list of changed proofs; the Rust provers share the zerocheck and the opening.

Declined:

| Suggestion | Saving | Why not now |
|---|---|---|
| One multiproof per round instead of paths | 1,900–3,500 WU on the earlier verifier | Uses 95% of the funded varops at 100 bits |
| Chain the transcript's capacity into a query's index row | A paragraph of `SECURITY.md`, lemma 8 | Changes the big step's verifier and both provers; the argument covers it |
| Absorb the constants' digest as more than one element | The multicollision count in lemma 7 | A row and Script bytes for a term that stands at 182 bits |
| Final polynomial of 2⁸ coefficients, one round less | 1,400–5,500 WU on the earlier verifier | Built and measured before the real circuit; to redo on it |
| Last-round leaves without their first element; 4-byte nonces; counted query numbers | 300–440 WU together | The same |
| Make the index exact | none | A carried bit and a constraint for a 2⁻³² effect |
| Constrain a constant row's unused cells | none | They reach nothing |
| Fold the leaf weights from the round's challenges | about 100 products | A special case per round |
| One running sum for the claim and the weight | about 200 B | Rearranges four constraints |
| Seed the indices from the challenge; small internal diagonal | about 200 B | Changes the big step's hash |
| One loop that widens and range-checks every list | 83 B | Costs 29M varops |
| The public columns as loops | none expected | Their terms are irregular |
| `bigstep.prove`'s opening through `whir.open_prove` | about 40 lines | Three trees and the machine's transcript; the Rust prover is the one used |
| Drop `Layout.where` | a few lines | It names the row in a failed check |
| Fall back to Python when the prover's library does not load | none | A broken build should show |
| Hash several leaves side by side | 5–10% of the big step's hashing | Measured; 30 lines |
| Branch-free field addition | 4% of a permutation | Measured; changes the code everything rests on |
