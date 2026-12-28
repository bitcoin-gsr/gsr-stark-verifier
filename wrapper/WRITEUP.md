# A zkVM proof verified in one transaction with restored Script: a measurement

This is a measurement, not new cryptography. It answers one question for the restored-Script discussion
(BIP 440 varops, BIP 441 opcodes, Tapleaf 0xC2, "GSR"): what does a STARK verifier for a real zkVM cost?

## Result

A proof of [ZisK](https://github.com/0xPolygonHermez/zisk) v1.5.0-alpha, a RISC-V zkVM over Goldilocks, is
verified by one tapleaf script in the transaction that spends it. No trusted setup.

| Verifier in Script | Spend |
|---|---:|
| ZisK's last proof checked directly (FRI, SHA-256), 128 bits | 266,853–294,663 WU |
| Two-step wrap, 100 bits | 70,994 WU |
| Two-step wrap, 128 bits | 97,173 WU |

Measured on a node running the GSR branch, with ZisK's real proof. At 100 bits the script is 12,170 B and the
witness 58,332 B in 42 items.

A real rollup settlement (two deposits, a transfer, a withdrawal) was mined on regtest under standard policy at
76,317 WU. The same batch with a direct RISC Zero verifier in the same covenant is 286,799 WU.

## Bytes bind, not varops

| | Varops used | Funded by the weight |
|---|---:|---:|
| 100 bits | 617.4M | 709.4M (87%) |
| 128 bits | 748.0M | 971.2M (77%) |

The verifier is paid for by its own bytes at BIP 440's 10,000 varops per WU. Prime-field arithmetic needs no new
opcode: a Goldilocks multiply is `OP_MUL OP_MOD` at 5,090 varops, a cubic-extension multiply 88,978.

## How the wrap is shaped for Script

zkVMs wrap their last proof for the EVM, usually in a pairing SNARK. Here the wrap targets Script instead.

1. **A big step** proves ZisK's last stage again from ZisK's own trace: 2¹⁸ rows, 207 columns, a zerocheck and
   one WHIR opening with Poseidon2 trees. It has over 100 queries and never goes on chain. Poseidon2 is cheap
   to verify inside a circuit.
2. **A last circuit** verifies the big step's verifier: 128 columns, 2¹⁵ rows, one Poseidon2 permutation a row.
   Its proof is a zerocheck and one WHIR opening with a single SHA-256 tree at blowup 2⁸. SHA-256 is cheap in
   Script.
3. **The script** checks that last proof: 21, 14, 11 and 9 queries at 100 bits, with 20-bit grinding and
   26-byte digests.

Of the 70,994 WU, the opening is 71%, the script 17%, the circuit's values and zerocheck 8%.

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
  target, its smallest error term is 101.0 bits on a proximity theorem of 2025 whose proof is published as an
  outline, and 100.4 with the weaker bound that is checked in Lean. At 128 bits they are 128.0 and 115.0. It models Poseidon2 as a random permutation, also inside the circuit, as
  every recursive STARK does.
- **Soundness also rests on Poseidon2,** in a width-8 Goldilocks instance that has no published test vectors.
- **The prover is slower:** 589 s for the settlement's batch against 375 s with RISC Zero on the same machine,
  461 s of it ZisK and 123 s the two steps. The two steps have since been made faster: 61 s and 17 s with 4
  threads, where they took 94 s and 170 s (`RESULTS.md`). The settlement was not timed again.
- **It needs GSR,** which is not active on Bitcoin.
- **Only the operator's settlement path was run.** The bridge's two exit paths hold the same verifier and were
  not settled.
- **ZisK v1.5.0-alpha** is a release its authors say is not for production. Nothing here is audited.

Code, parameters and reproduction: `README.md` and `RESULTS.md` in this folder.
