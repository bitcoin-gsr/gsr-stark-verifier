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
| | `measure.py` | Proves ZisK's proof through both steps and spends it on the node, about 2 h from nothing with the CPU's grinding |
| | `size.py` | The layout at the real size and the verifier's multiplications |
| | `slot.py` | The verifier in gsr-bridge's verifier slot: bound to the program's output, in the settle leaf |
| `prover/` | Rust, 1,034 lines | Both provers, and the permutation as a library for the Python trace. Their proofs equal the Python ones byte for byte |
| | `gpu/grind.swift` | The proofs of work on an Apple GPU (Metal): the same nonces as the CPU's search, about twelve times faster |
| `regscript/` | `gen.py`, `test.py` | The last proof's verifier as a RegScript program, to compare: 7,839 B against the Script's 12,450 B, see its README |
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
cd wrapper/prover && swiftc -O gpu/grind.swift -o target/release/grind
```

The second is optional, for a Mac: with `GRIND` set to that program's path the prover grinds on the GPU.

```bash
cd wrapper/big-step && python3 -B bigstep.py && python3 -B fastbig.py
```

```bash
cd wrapper/last-circuit && python3 -B test.py
```

```bash
cd wrapper/last-circuit && python3 -B measure.py
```

`measure.py 8 10` proves the last step at blowups 2⁸ and 2¹⁰ instead, with the fewest queries that keep the
bits. `size.py`, `slot.py` and `../security.py` run the same way. `zisk.py` and `measure.py` need ZisK's proving
key and its build with the patches applied (`zisk/README.md`, and `big-step/proofman-dump.patch` on pil2-proofman),
both under this repository's `build/`; `measure.py` also needs the node and the `gsr` CLI from `tools/build.sh`.
Builds and proofs are kept in `last-circuit/build/`.

## Security

**At the 100-bit setting, the target, every soundness error term of the two steps is at most 2⁻¹⁰⁰.** The terms
come from proven bounds, not from the conjecture about query soundness that most deployed STARKs rely on (ePrint
2024/1161 shows how much they rely on it). `security.py` computes each term; `SECURITY.md` has the argument.
Taken together, the claim bounds a forger's chance below 1/2 up to about 2⁹⁷ hash evaluations, of SHA-256 or
Poseidon2. The 128-bit setting is for comparison.

That holds under five assumptions:

1. **SHA-256 behaves as a random oracle.** The Script's Fiat–Shamir transcript, its Merkle trees and its proofs
   of work use it. Its digests are cut to 25 bytes, which makes a collision cost 2¹⁰⁰.
2. **Poseidon2 behaves as a random permutation** (Goldilocks, width 8), also where the last circuit checks it by
   equations (A1 in `SECURITY.md`). The big step hashes with it. It is much younger than SHA-256, with much
   less cryptanalysis.
3. **One theorem is only outlined in print.** WHIR's bounds in the range used here come from BCHKS25, theorem
   4.6, published with an outline of its proof. ArkLib has checked a weaker bound in Lean; under it no term
   falls below 100 bits either.
4. **The code does what `SECURITY.md` describes (A2).** Tests check it, including changed proofs that every verifier
   must refuse, and so did eight rounds of independent review (below). No cryptographer has reviewed it, and
   nothing is formally verified.
5. **ZisK is sound below its last stage (A3).** The two steps prove only ZisK's last stage again. What ZisK proved
   before it, and the error of its stage-2 argument, are taken as given. ZisK's own proven bits are not computed
   here, so end to end the weakest link may be ZisK.

Two things those bits are not:

- **Not all chance.** The last proof's prover finds a SHA-256 proof of work of 28 bits after each of its 16
  folding messages and of up to 35 bits before each round's queries. Each divides the next challenge's error by
  2 to its bits (ePrint 2024/1161, section 3.2). Without them the folding rounds would stand at 93.1 bits (74.8
  with the Lean-checked bound) and the queries at about 65.5. That is proven, but paid in hashes, which hardware
  makes cheaper, not in probability.
- **Not 100 bits against a quantum computer.** Nothing here uses elliptic curves or pairings, so Shor's
  algorithm breaks none of it. Grover's search halves the bits of a search, such as a proof of work or a hunt
  for a lucky transcript, so plan on about half the bits. No bound against quantum attackers is computed
  here. The Taproot output that holds the Script is not post-quantum at all: Shor's algorithm opens
  its key path.

## Limits

- **The two steps add proving time, and need a GPU to grind fast.** On 4 threads of an Apple M4 Pro the big
  step takes 61 s and the last proof about 5 min, plus 2³⁶·⁴ SHA-256 evaluations of grinding on average: about
  1 min on that machine's GPU (`gpu/grind.swift`, Metal only), 11.5 min on the 4 threads. All on top of ZisK's own
  proof. `RESULTS.md` has the breakdown.
- **Varops are 97% used at 100 bits,** 14M below the budget, in the slot form too. A multiproof with fewer
  digests funds less, but no draw of 20,000 comes near the limit (`RESULTS.md`). Any Script that adds work must
  be measured again.
- **Not one prover.** The big step proves the tables that a patched ZisK writes, and runs ZisK's wrap a second
  time to get stage 2 for its own challenges.
- **Public values are an input,** except in the slot form (`scriptgen.source(..., slot=)`), which fixes the
  program's key, checks that the 64 output words fit 32 bits, and compares the output's SHA-256 with its input.
- **One bridge settlement is verified, with the previous verifier.** `zisk-guest/settle.py` proves a batch of
  the rollup's program with ZisK and mines its settlement on regtest: 76,317 WU against 286,799 WU with RISC
  Zero, proved in 589 s against 375 s, with the verifier of 70,994 WU. With this one it needs a new ZisK proof,
  because the verifier is part of the bridge's id; that was not run, nor were the two exit leaves.
- **Poseidon2 of width 8** is the reference instance for Goldilocks, which has no known-answer test. A Merkle
  node is a truncated permutation, as in Plonky3.
- **A query's index is not read exactly.** The circuit splits the permutation's output as a number below 2⁶⁴,
  the verifier as one below p. A round of t queries at proximity δ errs by a factor of at most
  1 + t · 2⁻³² / (1 − δ), below 1 + 2⁻¹⁹ in every round.
- **Free cells without effect.** A constant's row leaves four bits unconstrained. No constraint or sum reads
  them there.
- **The witness is made in Python,** 1 s with the permutation from the prover's library and 12 s without. The
  Python provers are references for small systems only.
- **Sibling checkouts:** `slot.py` and `zisk-guest` expect gsr-rollup (with its gsr-bridge submodule) beside this
  repository, and on macOS the `DYLD_LIBRARY_PATH` that gsr-bridge's README sets for its consensus runner.

## Review

Eight rounds of independent review. The first three were on the toy this directory began as, the fourth on the
opening's size, the fifth on the finished system (one reviewer each for the circuit's soundness, the big step's
soundness, and minimalism), the sixth on the security argument, the seventh on the faster provers, the eighth
on the changes for size.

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
- **Round 8, on the changes for size (an outside reviewer, then correctness and minimalism): no break.** The
  correctness reviewer checked the multiproof's Script against the Python verifier, with duplicate indices and
  every split of a round's levels. Taken: `security.py check` proves nothing and checks the constraints'
  degree; rounds whose paths are all multiproof; changed proofs that hit a multiproof's digests; the Merkle
  caps' leftovers in the provers; one table for the digest's size; figures the documents had wrong (RISC
  Zero's baseline, the cost of a forgery, the index's bias, the list sizes).
- **The GPU's search (one reviewer, afterwards): no fault.** Its SHA-256 matched `hashlib` on 3,000 inputs,
  and it returns the smallest nonce, as the CPU's search does. Taken: the prover shows the program's errors
  and refuses a nonce out of range; dead code cut.
- **The big step:** no break. Taken: the constants' commitment is checked against the key's file, and the
  fixture's operands are asserted.
- **Minimalism:** the Python provers share one zerocheck, verifier and script generator share one replay, the
  tests share one list of changed proofs; the Rust provers share the zerocheck and the opening.

Declined:

| Suggestion | Saving | Why not now |
|---|---|---|
| The multiproof over every level, not the top 9 to 13 | about 40 WU | Needs 603M varops where 535M are funded |
| The public columns factored by their shared terms | about 400 B of Script | Needs the leaf rows aligned: a change to the circuit's layout |
| Chain the transcript's capacity into a query's index row | A paragraph of `SECURITY.md`, lemma 8 | Changes the big step's verifier and both provers; the argument covers it |
| Absorb the constants' digest as more than one element | The multicollision count in lemma 7 | A row and Script bytes for a term that stands at 182 bits |
| Other foldings and final polynomials | none | `security.py search` finds (5,4,4,3) lightest; the next, (4,4,4,4), is 2,700 WU heavier by the model |
| Last-round leaves without their first element; counted query numbers | 200–300 WU together, on an earlier verifier | Not redone on this one |
| 4-byte nonces | 20 WU | They allow 32 bits of grinding, not 35 |
| 37 bits of grinding before the second round's queries, for one query fewer | 976 WU, by the model | Two and a half times the grinding: 143 s on the GPU, 29 min on 4 threads |
| Blowup 2¹⁴ or 2¹⁵ for the last proof | 270–410 WU, by the model | Four to eight times the commitment's 2–3 min |
| Shorten the Security section to a pointer | about 25 lines | The assumptions belong here in plain words |
| Drop the code for rounds with no plain path levels | about 7 lines | Settings with more queries or smaller trees reach them; tested on a small system |
| Make the index exact | none | A carried bit and a constraint for a factor below 1 + 2⁻¹⁹ |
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
