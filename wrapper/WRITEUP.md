# A zkVM proof verified in one transaction with restored Script: a measurement

This is a measurement, not new cryptography. It answers one question for the restored-Script discussion
(BIP 440 varops, BIP 441 opcodes, Tapleaf 0xC2, "GSR"): what does a STARK verifier for a real zkVM cost?

## Result

A proof of [ZisK](https://github.com/0xPolygonHermez/zisk) v1.5.0-alpha, a RISC-V zkVM over Goldilocks, is
verified by one tapleaf script in the transaction that spends it. No trusted setup.

| Verifier in Script | Spend | Proven bits |
|---|---:|---:|
| RISC Zero's last proof at 100 proven bits | 161,727 WU | 100.0 |
| ZisK's last proof checked directly (FRI, SHA-256) | 266,853–294,663 WU | 128 |
| Two-step wrap, 100 bits | 53,701 WU | 100.0 |
| Two-step wrap, 128 bits | 74,546 WU | 128.0 |

Measured on a node running the GSR branch, with ZisK's real proof. At 100 bits the script is 12,450 B and the
witness 40,755 B in 46 items.

A real rollup settlement (two deposits, a transfer, a withdrawal) was mined on regtest under standard policy at
76,317 WU, with the previous verifier (70,994 WU). The same batch with a direct RISC Zero verifier at its stock
parameters in the same covenant is 286,799 WU.

## Bytes and varops both nearly bind

| | Varops used | Funded by the weight |
|---|---:|---:|
| 100 bits | 522.3M | 536.5M (97%) |
| 128 bits | 647.1M | 745.0M (87%) |

The verifier is paid for by its own bytes at BIP 440's 10,000 varops per WU, with little to spare at 100 bits.
Prime-field arithmetic needs no new opcode: a Goldilocks multiply is `OP_MUL OP_MOD` at 5,090 varops, a cubic-extension multiply 88,978.

## How the wrap is shaped for Script

zkVMs wrap their last proof for the EVM, usually in a pairing SNARK. Here the wrap targets Script instead.

1. **A big step** proves ZisK's last stage again from ZisK's own trace: 2¹⁸ rows, 207 columns, a zerocheck and
   one WHIR opening with Poseidon2 trees. It has over 100 queries and never goes on chain. Poseidon2 is cheap
   to verify inside a circuit.
2. **A last circuit** verifies the big step's verifier: 128 columns, 2¹⁵ rows, one Poseidon2 permutation a row.
   Its proof is a zerocheck and one WHIR opening with a single SHA-256 tree at blowup 2¹². SHA-256 is cheap in
   Script.
3. **The script** checks that last proof: 11, 9, 7 and 6 queries at 100 bits, with 25-byte digests, proofs of
   work of 28 bits after each folding message and up to 35 before each round's queries, and a multiproof over
   each round's top levels.

Of the 53,701 WU, the opening is 62%, the script 23%, the circuit's values and zerocheck 10%.

## What a settlement pays per payment

The proof is constant. A batch adds 48 B of data for each account it changes, so an off-chain transfer costs
96 WU at most, and nothing more when its accounts were already touched in the batch.

## Binary fields and one opcode

With one bit per byte, `OP_MUL` already computes a carry-less product, so a GF(2¹²⁸) multiply costs 65,032
varops, less than the Goldilocks³ multiply above. The cost is getting data into that form: 42,980 varops per
opened 64-bit word. By estimate, a binary-field opening of this size is then bound by varops, not bytes. A
carry-less multiply opcode (`OP_CLMUL`, as used by GHASH and CRC) would remove the packing; with it priced like
`OP_MUL`, the multiply is 26,224 varops. No binary-field verifier was built.

## What is not new

WHIR, the zerocheck, recursion over Poseidon2 and the two-step wrap are all known. The contribution is the
numbers, and the code that produces them.

## Limits

- **The security argument is our own and unreviewed** (`SECURITY.md`). At 100 bits, the setting we
  target, no error term is below 100.0 bits, on a proximity theorem of 2025 whose proof is published as an
  outline, or on the weaker bound that is checked in Lean. At 128 bits the smallest terms are 128.0 and 115.0.
  It models
  Poseidon2 as a random permutation, also inside the circuit, as every recursive STARK does. About a third of
  the last proof's query bits are proof of work, not chance.
- **Soundness also rests on Poseidon2,** in a width-8 Goldilocks instance that has no published test vectors.
- **The prover is slower:** ZisK takes about 8 minutes on 14 cores before the two steps. The two steps then
  take about 6 minutes on 4 threads, plus grinding: 11.5 minutes on those threads, or about 1 minute on the
  laptop's GPU in a separate benchmark (`RESULTS.md`). The settlement was proved before the grinding: 589 s
  against 375 s with RISC Zero.
- **It needs GSR,** which is not active on Bitcoin.
- **Only the operator's settlement path was run.** The bridge's two exit paths hold the same verifier and were
  not settled.
- **ZisK v1.5.0-alpha** is a release its authors say is not for production. Nothing here is audited.

Code, parameters and reproduction: `README.md` and `RESULTS.md` in this folder.
