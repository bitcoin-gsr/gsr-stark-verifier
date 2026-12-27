# Script primitives for a ~50 KB STARK verifier

Measured on the pinned gsr node, 2026-12-22. Weights in WU. "Floor" is the weight the varops need:
(varops + 500,000) / 10,000. A spend weighs whichever is larger, its bytes or its floor.

## Answer

- **Prime fields need no new opcode.** The WHIR openings of an earlier study (gsr-script-wrap, unpublished) are
  measured at 35,396–62,677 WU at 100 proven bits, using 49–56% of their varops budget. At 128 proven bits the
  model gives 76,748 WU for a 2²²-coefficient opening, with a floor of 36,331 WU. Bytes bind.
- **Binary fields are not slow in Script.** With one bit per byte, `OP_MUL` computes a carry-less product. A GF(2¹²⁸)
  multiply costs 65,032 varops, less than our Goldilocks³ multiply (88,978). Earlier notes assumed binary-field
  arithmetic would be very expensive; that was wrong.
- **What is slow is getting data into that form:** 42,980 varops per opened 64-bit word.
- **The 50 KB entry's design would be varops-bound today.** The entry is a binary-field opening with 47 openings at
  128 bits. Its estimated floor is 46,000–102,000 WU, against 56,000–68,000 WU of bytes.
- **One general opcode fixes that: a carry-less multiply (`OP_CLMUL`).** It takes the floor to 16,000–33,000 WU, so
  the spend becomes 56,000–68,000 WU.
- **The real gain over a prime field comes from the security bound, not the field.** The binary design saves 11–27%
  against 76,748 WU. Its 47 openings rest on the entry's Lean-checked list bound for random Reed–Solomon codes over
  GF(2⁶⁴), made for its own parameters. Under the Johnson bound it needs 71 openings.
- **The blockers are off-chain:** a wrapper circuit that verifies ZisK's last proof, and a prover for it. Neither
  exists.

## Kernels, measured

`kernels.py` checks every result against Python, except the `OP_CLMUL` stand-in.

| Kernel | Varops | Script |
|---|---:|---:|
| GF(2⁶⁴) multiply, one bit per byte | 43,000 | 231 B |
| GF(2¹²⁸) multiply, one bit per byte | 65,032 | 430 B |
| 64-bit by 128-bit multiply, one bit per byte | 54,368 | 430 B |
| Packed to one bit per byte, per 64-bit word, 4 words at once | 42,980 | 3,269 B |
| Same, one word at a time | 78,516 | 601 B |
| Goldilocks³ multiply (`zisk/verifier/packed.py`) | 88,978 | 284 B |
| Goldilocks multiply, `OP_MUL` then `OP_MOD` | 5,090 | 11 B |
| GF(2¹²⁸) multiply, packed, if `OP_CLMUL` cost what `OP_MUL` costs (stand-in) | 26,224 | 23 B |
| `OP_MUL`, 8 B / 64 B / 128 B operands | 1,048 / 6,368 / 20,128 | 1 B |

How the binary multiply works:

- Spread the bits of each element one per byte.
- `OP_MUL` the two values. Each byte of the product counts at most 128 pairs, so nothing carries between bytes.
- `AND` with `0x01` bytes to keep the parity of each count.
- Fold twice through the field polynomial, with another small `OP_MUL` and an `ADD`, then mask again.

## Opening of 2²² coefficients at 128 proven bits

| Design | Bytes | Floor today | With `OP_CLMUL` | With field opcodes |
|---|---:|---:|---:|---:|
| Prime field (BabyBear⁵), WHIR, Johnson bound, blowup 2⁷, queries 30/19/15/13 (model) | 76,748 WU | 36,331 WU | not needed | lower, not needed |
| Binary field, the entry's shape, 47 openings (estimate) | 56,000–68,000 WU | 46,000–102,000 WU | 16,000–33,000 WU | 4,000–6,000 WU |

The two rows count the same things: the opening, its script and the transaction, not the wrapped statement.

**Binary bytes:**
- 47,600–54,600 B of rows, Merkle paths with 32-node caps, the opening's front and item prefixes
  (an unpublished note on BEEP, section 7b).
- 8–13 KB of script: the measured WHIR scripts are 5.6–9.3 KB, plus 3.3 KB of masks.
- 400 WU for the transaction.

**Binary varops** (`estimate.py`):
- The low count, from the shape: 700 narrow and 3,400 wide multiply-adds, 1,372 opened words.
- The high count, from that note: 3,500 narrow and 5,000 wide, 2,208 words.
- Both include 1,100 SHA-256 calls and gsr-script-wrap's measured 1.4× glue.
- The wrapped statement adds more: 50–300M varops today by that note's guess.

## Which primitives matter

1. **`OP_CLMUL`, a carry-less multiply.** It is general: GHASH (AES-GCM), CRC-32C and every binary-field proof
   system use it. It is needed only if a verifier uses a binary field. It removes both the spreading and the
   parity masks.
2. **Field opcodes for prime fields** (`bips/bip-unknown-ring-register.md`).
   - At the draft's placeholder prices a Goldilocks³ multiply would cost about 6,000 varops instead of 88,978.
   - Narrow verifiers do not need them, since their floors are half their bytes.
   - Wide verifiers would gain, like ZisK's direct one, whose varops are 82% of its budget, but only once their
     bytes shrink below the floor.
   - The draft's p = 2 mode does not help: at one byte per coefficient, its formula prices a GF(2⁶⁴) multiply far
     above the emulation.
3. **Nothing else.**
   - SHA-256 covers Merkle trees, the transcript and proofs of work, at about 9,000 varops per 32 B path level.
   - Loops would allow a pruned multiproof, which saves about 3.6 KB. Fixed-shape paths are simpler.

## What a 50 KB-class verifier still needs, none of it an opcode

- **A wrapper circuit** that verifies ZisK's last proof (its BLAKE3 trees and FRI) inside a narrow circuit, and a
  prover for it.
  - Its size decides the opening (2¹⁸ or 2²² coefficients) and the extra proving time.
  - The 76,748 WU row's blowup of 2⁷ needs a prover that commits 2²⁹ elements.
- **For fewer queries than the Johnson bound allows: a proven list bound for the field and domain used.**
  - The entry's bound covers random domains over GF(2⁶⁴), for its parameters.
  - DKT26 gives Goldilocks about 5%.
- **32-byte digests for 128-bit collision resistance.**

## Not verified

- No binary-field verifier is built. The operation counts are estimates, and the high count is the earlier note's.
- The `OP_CLMUL` figure uses `OP_MUL`'s price for the same operand sizes; a real opcode would be priced by BIP 440
  benchmarks.
- Field-opcode prices are the draft's placeholders.

## Reproduce

```bash
python3 -I -B wrapper/script-primitives/kernels.py
python3 -I -B wrapper/script-primitives/estimate.py
```

The prime row comes from a parameter search over `whir_model.py` (BabyBear⁵, 2²² coefficients, 128 bits, 32-byte
digests) in an unpublished BEEP model.
