# Soundness of the two-step wrapper

Every error term of the two steps, written out and computed for the parameters the code uses. The terms of the
WHIR opening come from published theorems; the rest is argued here. Nothing in this file is peer reviewed or
machine checked.

```bash
cd wrapper && python3 -I -B security.py
```

## Result

A *term* is the soundness error of one verifier message: b bits means that a false claim survives that message
with probability at most 2⁻ᵇ.

| Setting | Smallest term | With the Lean-checked bound | Where |
|---|---:|---:|---|
| 100 bits | 100.0 | 100.0 | collisions of the last proof's 25-byte digest; next, its queries at 100.5 and 100.2 |
| 128 bits | 128.0 | 115.0 | hash collisions; with the checked bound, the big step's queries |

- **100 bits is the target setting.** It holds with either bound: the big step's first round has one query more
  than the first column needs, for the second. The 128-bit setting is given for comparison.
- **These are single terms.** With the constants of the claim below, a forger's chance stays below 1/2 up to
  about 2⁹⁷ and 2¹²⁵ hash evaluations.
- **Some of the bits are work.** The last proof grinds: before each round's queries the prover finds a nonce
  whose hash into the transcript has its top 35, 29, 34 or 35 bits zero (33, 33, 34, 30 at 128), and 28 after
  each folding message. A round's error then counts once per 2ᶻ hash evaluations, not per one (lemma 4). Of the queries'
  100.5 bits, about 65.5 are chance and 35 are work.
- **The two terms the parameter model (`script-primitives`) did not count do not lower the first column.** The
  challenge that joins the three tables has a term of 128.6 bits or more at 100 bits and 129.0 or more at 128.
  Without an out-of-domain sample after the first commitment, each challenge of the two arguments loses the
  list size (4 to 13 bits) and stays above 150.
- **The first column rests on a theorem that is only outlined in print.** WHIR's bounds this far from the code
  (the Johnson regime, where several codewords can be close to a word) rest on BCHKS25, theorem 4.6, stated
  with a proof outline. The Ethereum Foundation's soundcalc rests on it too. ArkLib has checked a weaker bound
  in Lean; the second column uses that one (`security.py checked`).
- **One setting is at the edge.** Theorem 4.6 prints its multiplicity without a factor 2 that its derivation
  has (Sources). Read as printed (`security.py printed`), the first column is 100.0 and 128.0, and 127.1 where
  the big step runs at blowup 2³ instead of the 2² the results use.
- **Assumed, not proven:** Poseidon2 behaves as a random permutation, also where a circuit evaluates it (A1);
  the code implements what this file describes (A2); the error of ZisK's stage-2 argument (A3); ZisK's own
  soundness below its last stage.

## Statement

The claim has two parts, one for each hash.

1. **SHA-256 as a random oracle.** Take a prover with Q queries. Except with probability
   Q · ε₁ + 3 (Q² + 1) / 2ᵈ, when the Script accepts, the trace decoded from the prover's queries satisfies the
   last circuit's constraints. ε₁ is the largest error of the last proof's messages, a ground one divided by
   2ᶻ (lemma 4), and d the digest's bits, 200 or 256.
2. **Poseidon2 as a random permutation,** which the prover may also invert, and SHA-256 as a random oracle for
   the constants' digest. A prover with Q queries finds constants and a trace that satisfy the last circuit's
   constraints, for public values that no tables of ZisK's last stage satisfy, with probability at most
   Q · ε₂ + 4 Q² / 2²⁵⁶ + Q⁵ / 2⁷⁷⁴. ε₂ is the largest error of the big step's messages and of the three
   challenges of lemma 7. In this part a permutation row of the trace holds if it agrees with the permutation.

**Claim.** Under A1 to A3, a prover with Q hash queries makes the Script accept public values that no tables of
ZisK's last stage satisfy with probability at most 2Q / 2ᵃ + 8Q² / 2²ʰ, a the smallest argument term in bits
and h the smallest hash term.

| | Assumption | Used for |
|---|---|---|
| A1 | Nobody finds such constants and a trace for Poseidon2 itself, whose rows the circuit checks by equations, in the time of Q evaluations with a better chance than part 2 gives | joining the parts |
| A2 | The code is right: the last circuit's constraints hold only for an accepting run of the big step's verifier; that verifier and the Script implement the protocols below; `zisk.air()` is ZisK's constraint; the constants' tree commits to ZisK's constants | lemmas 5 to 7 |
| A3 | For any stage-1 table, ZisK's stage-2 argument is wrong for at most 2³⁰ / \|F\| of its challenges | lemma 5, first term |

A3's figure is generous: the constraint has degree at most 40 in the two challenges, on 2¹⁸ rows.

## The two protocols

F is Goldilocks³, 2¹⁹² elements. A table is one multilinear polynomial with base-field coefficients, committed
as a Merkle tree over its Reed–Solomon codeword. Rates are 2⁻² or 2⁻³ in the big step and 2⁻¹² in the last
proof.

**The big step** (Poseidon2 transcript and trees; `big-step/bigstep.py`). The constants' tree is fixed in the
verifier.

1. The prover commits to stage 1, ZisK's witness columns. The verifier draws α, γ. The prover commits to
   stage 2, the columns of ZisK's lookup sums.
2. The verifier draws the constraints' challenge and a point τ. A zerocheck of 18 rounds, each of degree 9,
   ends at a point z.
3. The prover sends 642 values of the columns at z, in 111 groups by table and row offset. The verifier runs
   ZisK's constraint on them.
4. Challenges θ, ϑ combine the values into one claim. A sumcheck of 25 rounds of degree 2 reduces it to the
   three tables at one point r. The prover sends those three values.
5. A challenge μ joins the tables into one, and one WHIR opening proves its value at r. A query opens the three
   trees at the same index.

**The last proof** (SHA-256 transcript and tree; `last-circuit/argument.py`). The transcript starts with the
constants: the public values, and the big step's roots, challenges and sums.

1. The prover commits to the trace. The verifier draws a point τ and the constraints' challenge β.
2. A zerocheck of 15 rounds, each of degree 8, ends at z.
3. The prover sends 126 values of the columns at z, for this row and the next. The verifier evaluates the
   public columns and the constraints.
4. A challenge θ combines the values into one claim, and one WHIR opening proves it.

Neither protocol samples the committed polynomial out of domain before step 2.

## Lemmas

Write ρ for a code's rate and δ = 1 − √ρ (1 + 1/2m) for the proximity parameter of a round. The integer m ≥ 3,
the *multiplicity*, is the analysis's choice; the verifier does not depend on it. `security.py` picks for each
round the one that makes the smallest term largest.

**Lemma 1 (base field).** A codeword that agrees with a base-field word on more points than its degree has
base-field coefficients.

*Proof.* The evaluation domain is in the base field. Let φ be the Frobenius map. On the agreement set the
codeword u takes base-field values, so φ(u) = u there. φ(u) is a codeword, and u − φ(u) has more zeros than its
degree, so it is zero. ∎

A leaf of a first-round tree is parsed as base-field words, so every codeword within δ of a commitment has
base-field values on every row. The constraints that read three cells as one extension element rely on this.

**Lemma 2 (no out-of-domain sample).** Let f be a committed word and Λ the codewords within δ of it, |Λ| ≤ ℓ.
Take rounds that, for a prover bound to one polynomial u, have errors ε_j and end in a claim Σ u·w = v. Run on f
and followed by a proximity test of that claim, they have errors ℓ · ε_j, then the test's own.

*Proof.* Call a transcript doomed if its claims so far are false for every u in Λ. A round leaves it doomed
unless its challenge frees at least one u, which by a union bound happens with probability at most ℓ · ε_j. If
the last round leaves it doomed, no codeword within δ of f satisfies the claim: such a codeword would be in Λ.
That is the test's own notion of a false claim. If the transcript is not doomed at the start, some u in Λ
satisfies the statement, and decoding f lists it. ∎

ℓ is at most (m + ½) / √ρ, the number of codewords the Guruswami–Sudan decoder of multiplicity m can return. It
is 2⁴ to 2¹³ here, against a field of 2¹⁹². WHIR's own first rounds carry the same factor for the same reason:
it samples each later commitment out of domain, not the first.

**Lemma 3 (joining the tables).** Take the words f₀, f₁, f₂ under the three roots, f₀ (the constants) an exact
codeword. Except for a fraction err of the challenges μ, every codeword within δ of f₀ + μ f₁ + μ² f₂ is
f₀ + μ u₁ + μ² u₂ for codewords u₁, u₂ that agree with f₁, f₂ on one common set of density 1 − δ. The pairs
(u₁, u₂) that agree with f₁, f₂ on such a set number at most ℓ.

*Proof.* The first part is BCHKS25, theorem 4.6, for three words and powers of one challenge: err is twice
the bound for two words. A codeword that agrees with the codeword f₀ on that set is f₀. For the count, take
ℓ + 1 such pairs. Two different pairs give the same joined codeword for at most two values of μ, so for some μ
the ℓ + 1 joined codewords differ, and all are within δ of the joined word. That is one more than its list
holds. ∎

For each pair, three claimed values that are not all right give a wrong joined claim except for two values of μ.

**Lemma 4 (the opening).** WHIR, theorem 5.2: for a word and a claim fixed before its first message, the
errors are

- a folding round: 3 ℓ / |F| + err, err the bound of BCHKS25, theorem 4.6, for two words of the folded code;
- an out-of-domain sample of the next commitment: 2^(its variables) · ℓ² / 2|F|;
- a round's t queries and their combining challenge: (1 − δ)ᵗ + ℓ (t + 1) / |F|;
- a round of the sumcheck on the last polynomial: 2 / |F|,

with ℓ the list size of the code in question. `script-primitives/whir_model.py` computes the first three as
the Ethereum Foundation's soundcalc does.

*Grinding,* in the last proof only. After a folding round's message, and before a round's queries, the prover
sends a nonce, and the transcript goes on only if the hash that takes it in has its top z bits zero, the hash's
first 8 bytes read as a little-endian number; the next challenge comes from that hash. Each hash query has those bits with probability 2⁻ᶻ, independent of the challenge it
leads to. So a prover with Q queries reaches a challenge in the round's bad set with probability at most
Q · 2⁻ᶻ ε, and the round's term is ε · 2⁻ᶻ. This is Block and Tiwari's treatment of FRI's grinding (Sources), and
it adds no assumption beyond SHA-256 as a random oracle. Against a quantum prover, Grover's search halves z.

**Lemma 5 (the big step).** The errors of the big step's messages are:

| Message | Error at most |
|---|---|
| α, γ | ℓ · 2³⁰ / \|F\| (A3) |
| The constraints' challenge and τ | ℓ · (18 + 275) / \|F\|, 275 the constraint's degree in its challenge |
| A zerocheck round | ℓ · 9 / \|F\| |
| θ, ϑ | ℓ · 753 / \|F\| |
| A round of the batching sumcheck | ℓ · 2 / \|F\| |
| μ | ℓ · 2 / \|F\| + err of lemma 3 |
| The opening's messages | lemma 4 |

*Proof.* Lemma 2 with these rounds, for a pair (u₁, u₂) of lemma 3. For α, γ the list is that of the stage-1
tree alone, of the same size. The zerocheck's sum is multilinear in τ. A zerocheck round's polynomial has
degree 9 with its factor eq(τ, ·). If a sent value differs from the polynomial's, the combined claims differ
unless (θ, ϑ) is a root of a nonzero polynomial of degree at most 642 + 111. After μ, lemma 3 turns "the three
values are wrong for every pair" into "no codeword near the joined word satisfies the claim". ∎

**Lemma 6 (the last proof).** The same with one tree and no μ: ℓ · (15 + 60) / |F| for τ and β, ℓ · 8 / |F|
for a zerocheck round, ℓ · 164 / |F| for θ, then lemma 4. The 134 constraints are 60 powers of β: 23 are
extension elements, and the 111 others go in threes as v₀ + X v₁ + X² v₂, which by lemma 1 is zero on a row
only if each of the three is.

**Lemma 7 (challenges drawn inside the last circuit).** The trace holds the big step's transcript, so three
challenges are outputs of permutation rows of the trace itself: κ, then `lam` and `gam` on the machine's last
two rows. A machine row absorbs the value it reads and its instruction word. The word gives the cell read, the
multiplicity and the operation. The row's result follows from these, from the row's output, and from the
accumulator and the register, which are results of earlier rows; the register starts at zero. So what a row
adds to the sums below is fixed by the permutation queries up to its own.

*The lookups.* One sum of N = 44,464 fractions c / (`gam` − a) must end at zero: for a row's result, for the
value it reads, for its word, and for each word of the program's text. The pole a is i + `lam` · x for a value x
of cell i, and i + `lam` · w − `lam`² for a word w of row i. The lookups *hold* if the fractions cancel as
written: every row's word is the program's, and every value read is the result of the cell it names.

- `gam`. Everything is fixed before `gam` but the last row's result, which is linear in it. A zero denominator
  leaves a step of the sum free and needs one of N values. Otherwise the sum, cleared of denominators, is a
  polynomial in `gam` of degree below N. So a sum that is not zero as a function of `gam` ends at zero for
  fewer than 2N values.
- `lam`. If the lookups do not hold, the sum is zero as a function of `gam` only if two fractions with
  different poles as written have the same pole at this `lam`. Everything is fixed before `lam` but the last
  row, which is chosen when `lam` is known: the circuit fixes its value to zero, so only its word is free. The
  fraction of the program's last word can then cancel in four ways: against the last row's word, which is then
  the program's and reads nothing; against its read, whose pole is one of 6⁶ cell numbers; against its result,
  for 16 values of `lam`; or against a fixed fraction with another pole. Two different poles agree for at most
  two values of `lam`. Once the last row is the program's, a fraction that does not cancel as written needs
  another fixed one. Fewer than 4N + 2 · 6⁶ + 18 values of `lam` in all.

*κ.* One cell compares 144 values of the run with the verifier's constants, as a sum by powers of κ. The row
before κ absorbs a digest of the constants, one element of F. Constants that differ from the run's values pass
for at most 143 values of κ. A prover with several sets of constants under one digest tries each: grant it
four, for 4 · 144 / |F|. Five sets under one 192-bit digest take Q⁵ / 2⁷⁷⁴ of luck, below 2⁻¹³⁴ for Q up to
2¹²⁸.

Given these, A2 says that a satisfying trace is an accepting run of the big step's verifier on the public
values.

**Lemma 8 (Poseidon2's trees and sponges).** Take a prover with Q queries to the permutation and its inverse.
With probability at most 4 Q² / 2²⁵⁶ it does one of these: open two leaves at one position under one root; open
a leaf under a root that a transcript absorbed before the rows of the leaf and its path were queried; reach a
row of a sponge without having queried the rows before it in order; change the program's text under its digest.

*Proof.* A tree's node is the first four elements of the permutation of its two children, so the inverse
permutation gives other children for any node. But a path ends in a leaf, and a leaf is a sponge that starts
from a zero capacity, as each transcript does. Walk an accepted chain of rows from that start. The first row is
a forward query: an inverse query returns a zero capacity with probability 2⁻²⁵⁶. If a row is a forward query,
the row above it is a forward query made later: otherwise a fresh draw has to meet 256 fixed bits. So every row
is a forward query made after the row under it. Two chains that end in one value then need two forward queries
that agree in 256 bits, and a chain that ends in a root fixed earlier needs one query that meets it. In all,
fewer than 4 Q² pairs of queries, 2⁻²⁵⁶ each. ∎

A transcript's challenge is therefore a fresh output, drawn after everything under it.

*The query indices* are different: an index is the output of a row that holds the round's seed and a counter,
not the transcript's capacity. A prover can query such rows for seeds of its choice before it commits, and fit
a commitment to some of them. This gains nothing. A commitment passes a seed only if all t indices fall in one
set of positions of density 1 − δ. By a Chernoff bound over all such sets, no set holds the indices of more
than a fraction 8 (1 − δ)ᵗ of the earlier seeds, plus a few more seeds than the tree has leaves. With at most
2¹²⁸ earlier seeds and 2²⁷ leaves among 2¹⁹² seeds, the queries' term grows by less than 2⁻⁶⁰ of itself and
by 2⁻¹⁶⁴.

## Proof of the claim

1. **Part 1.** The last proof's messages have the errors of lemma 6, and the proof is compiled with a Merkle
   tree and Fiat–Shamir over SHA-256. The BCS theorem gives the bound, and decoding the committed leaves gives
   the trace.
   The Script checks each path below a round's top 9 to 13 levels on its own, and the top levels as one
   multiproof that uses every digest once: it accepts exactly the leaves that plain paths would.
2. **Part 2: the trace to the big step's proof.** By lemma 8 the prover has queried every permutation row of
   the trace in order. By lemma 7 and A2 the trace is then an accepting run of the big step's verifier with its
   Merkle paths: a proof of the big step, made with Q queries.
3. **Part 2: the big step's proof to ZisK's constraint.** The big step's messages have the errors of lemma 5,
   each challenge is a fresh output (lemma 8), and its trees bind (lemma 8). So the argument of BCS applies with
   rows in place of oracle queries: the tables under the roots are within δ of codewords that satisfy ZisK's
   constraint on every row for the drawn α, γ, and by A3 the stage-1 table is a valid one.
4. **Joining them.** A prover against the Script gives, by part 1, a prover that finds a satisfying trace with
   Poseidon2 in place of the permutation. A1 bounds it by part 2. The two error terms add to 2Q / 2ᵃ, the two
   collision terms and the digest's to less than 8Q² / 2²ʰ. ∎

## The terms

Bits, from `security.py`, with the big step at blowup 2².

| Term | Big step, 100 | Big step, 128 | Last proof, 100 | Last proof, 128 |
|---|---:|---:|---:|---:|
| log₂ ℓ of the first round | 7.6 | 7.0 | 10.0 | 12.6 |
| ZisK's stage-2 challenges (A3) | 154.4 | 155.0 | | |
| zerocheck: point and constraints' challenge | 176.2 | 176.8 | 175.7 | 173.2 |
| zerocheck: a round | 181.2 | 181.8 | 179.0 | 176.4 |
| combining the values | 174.9 | 175.4 | 174.6 | 172.0 |
| batching sumcheck: a round | 183.4 | 184.0 | | |
| joining the tables: the claims | 183.4 | 184.0 | | |
| joining the tables: proximity | 128.6 | 131.5 | | |
| opening: folding rounds | 117.6 | 128.5 | 121.1 | 129.6 |
| opening: out-of-domain samples | 151.0 | 155.0 | 145.0 | 146.8 |
| opening: queries | 101.9 | 128.5 | 100.5 | 128.9 |
| Poseidon2: trees and sponge; SHA-256: collisions | 128.0 | 128.0 | 100.0 | 128.0 |

The last proof's folding and query terms include its grinding: at the same multiplicities, without it they
would be 93.1 and about 65.5 at 100 bits, and 74.8 and about 65.2 with the Lean-checked bound.

In the last circuit, at any setting: κ 182.8, `lam` 174.0, `gam` 175.6.

- **At blowup 2³** the big step's queries give 101.4 and 128.0 bits.
- **The multiplicities** are (96, 256, 12, 6, 128, 4, 6) for the big step at 100 bits and (64, 64, 8, 16, 6, 3,
  3) at 128; (16, 16, 256, 12) and (96, 96, 64, 48) for the last proof. A larger one raises the queries' term and
  lowers the folding and joining terms.
- **With the Lean-checked bound** the folding and joining terms are smaller, so the multiplicities are too:
  100.4 and 115.0 bits for the big step at 2², 100.2 and 113.4 at 2³, 100.2 and 115.9 for the last proof's
  opening, whose smallest term overall stays the digest's collisions at 100.0 bits at the 100-bit setting. At
  2² the joining term is then the smallest, 100.4. With the first round's 102 and 68 queries that the first
  column asks for, the big step would stand at 99.7 and 99.8; it has 103 and 69. Reaching 128 this way takes
  more queries or grinding in both steps.

## What this does not cover

- **A1.** A random permutation has no equations, so part 2's model cannot be built. A known attack class uses a
  circuit deep enough to compute the Fiat–Shamir hash of its own proof (KRS25). Here the big step's statement
  is ZisK's fixed last-stage constraint.
- **A2.** The circuit was tested and reviewed, not proven: 134 constraints, 22 changed proofs rejected at each
  setting, eight review rounds (`README.md`). Rounds 5 and 6 found three breaks of this kind and three smaller
  gaps, all fixed; the sixth round's were found by writing lemma 7. The constants' tree is computed by the Rust
  prover alone.
- **A3 and everything below it.** ZisK's stage-2 argument is taken as its authors built it, and so is the chain
  of recursive proofs under the last stage, which ZisK's calculator puts at 128 proven bits.
- **Theorem 4.6's proof.** Only its outline is in BCHKS25. The proof is attributed to a paper of Haböck that
  was not read for this file. ArkLib's WHIR theorem itself is not formalised, only the agreement bound.
- **Poseidon2 itself.** The width-8 Goldilocks instance has no published test vectors, and the random
  permutation model says nothing about its algebra.
- **Small biases.** A SHA-256 challenge coefficient is ten bytes mod p, within 2⁻¹⁶ of uniform. A query index
  in the circuit is read with a bias that multiplies a round's error by less than 1 + 2⁻¹⁹ (`README.md`).
  BCHKS25's rate is (dimension − 1) / length; the model uses dimension / length.

## Sources

- **WHIR:** Arnon, Chiesa, Fenzi, Yogev, ePrint 2024/1586, theorem 5.2 and definition 4.9. Statements taken
  from two transcriptions that agree (ArkLib's blueprint, M. Puškin's 2026 thesis at Tartu) and the authors'
  parameter script, not from the paper.
- **BCHKS25:** Ben-Sasson, Carmon, Haböck, Kopparty, Saraf, ePrint 2025/2055, read in an author's copy of
  2025-11-11: theorems 1.5 and 4.6, lemma 3.1. Theorem 1.5 has m = ⌈√ρ / 2η⌉ for η = 1 − √ρ − δ; theorems 4.2
  and 4.6 print ⌈√ρ / η⌉. soundcalc uses the first and calls the second a typo that the authors confirmed.
- **ArkLib:** github.com/Verified-zkEVM/ArkLib at 5ef00c6, `blueprint/src/proof_systems/whir.tex`, theorem
  `mca_rs_johnson`: error (words − 1) · n² (m + ½)⁷ / (3 ρ^1.5 |F|), n the code's length.
- **soundcalc:** github.com/ethereum/soundcalc at aa654545 (2026-11-16), `pcs/whir.py` and
  `proxgaps/johnson_bound.py`.
- **BCS:** Ben-Sasson, Chiesa, Spooner, "Interactive Oracle Proofs", TCC 2016, with round-by-round soundness
  as in Canetti et al., STOC 2019.
- **KRS25:** Khovratovich, Rothblum, Soukhanov, "How to Prove False Statements", ePrint 2025/118.
- **Grinding:** Block, Tiwari, "On the Concrete Security of Non-interactive FRI", ePrint 2024/1161, section 3.2.
- **Guruswami, Sudan,** "Improved decoding of Reed–Solomon and algebraic-geometry codes", 1999.
