# The last proof's verifier in RegScript

The same verifier as `../last-circuit`'s Script, written for Jeremy Rubin's
[RegScript](https://github.com/JeremyRubin/regscript) (leaf `0xda`), to compare the two on one proof.

| At 100 bits | GSR Script | RegScript |
|---|---:|---:|
| Verifier | 12,450 B | 7,839 B |
| Proof, as the verifier reads it | 41,255 B | 41,255 B |
| Spend | 54,201 WU | 49,481 WU |
| Compute | 522M varops, which the weight funds | 770,474 ticks: a declared budget of 192,635 CU, 3.9 times what the weight gives |
| Spends a block holds | 73, by weight | 20, by the 4,000,000 CU a block allows; 80 by weight |

The verifier is 37% smaller and the spend 9% lighter. The proof is four fifths of the spend and is the same in
both. RegScript counts compute apart from weight, and there this verifier takes 4.8% of a block.

The proof here has 831 digests in its Merkle paths where `../README.md`'s has 811. That is chance: the indices
differ. So the Script's column adds those 500 B to its measured 53,701 WU.

## What differs

One thing: the transcript absorbs at most 60 words in a hash. RegScript's `HASH` takes 1,024 bytes, and the
Script's verifier absorbs the constants, the opened values and the final polynomial each in one longer hash.
`whir.CHUNK` and the Rust prover's `ABSORB_CHUNK` switch it on; without them both work as before. The proof's
size and every parameter stay as they are.

Like the measured Script, the program reads the statement from the witness. Neither is yet the bridge's
verifier slot, which fixes the program's key.

## How it is built

`gen.py` writes the program and the witness stream.

- Field elements are 24 bytes, three words. `asm.py` has the arithmetic as routines on a stack (`m0`), and one
  store (`m1`) holds every named value.
- The regular parts are loops and routines: the transcript, the zerocheck, Poseidon2's constraints on 24 words,
  the opening's rounds with their leaves, paths and multiproofs, the weight.
- The irregular part is not code: the public columns, the other constraints and the weight's columns, 2,485
  traced operations. It is 2,740 codes of three bits with their slots of ten bits apart, 3,288 B, which a routine
  of 128 B interprets.
- 696 B are Poseidon2's round constants.

## What is checked

`test.py` runs his reference interpreter on the program his assembler makes.

- The small system's proof is accepted. 26 changed proofs are rejected: each change of `../last-circuit`'s tests.
- So is its stream a byte longer, a byte shorter, or with one bit changed, at 60 places.
- A program that asks for 14 bits more of any proof of work rejects the proof.
- The multiproof's routines agree with `whir.multi_ok` on 1,200 small trees, 136 of 300 index sets with a repeat.
- `test.py real`: the 100-bit proof of ZisK's proof is accepted and 22 changed ones are rejected.

```
REGSCRIPT=<a checkout of RegScript> python3 -B test.py
```

## Review

One reviewer compared the program with `argument.verify` check by check and found no check missing. From its
notes: `build` now asserts that no round's tree is deeper than the first, and the tests gained the changed
streams. A second reviewer made the program a quarter smaller, from 10,342 B: the codes as two streams, the
opening's rounds as shared routines, one reduction routine, the tie value as a loop.

Not taken:

| What | Saves | Why not |
|---|---:|---|
| `mul`, `add` and `sub` on the shared reduction routine | 218 B | 73,000 ticks more, 9% |
| The weight's terms by the general routine alone | 141 B | 161,000 ticks more |
| `mono` as one loop; `add` and `sub` in one body; smaller tables | about 115 B, estimated | Not tried |

## Limits

- Measured against RegScript's draft at commit `535375fa`, with its Python interpreter. The numbers move as the
  draft does.
- The default budget, 164 CU plus one per witness byte, does not cover the run. The program declares `BUDGET`.
- The size was worked on less than the Script's. The ticks were not worked on.
- His draft for a compressed program is not used.
