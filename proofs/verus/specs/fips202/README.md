[//]: # (SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT)

# Verus specification of FIPS 202

These files define the SHA-3 functions that ML-KEM uses, following
[FIPS 202][fips202].

| FIPS 202 | Definition |
| --- | --- |
| θ | `keccak_theta` in [`keccak.rs`](keccak.rs) |
| ρ and π | `keccak_rho_pi` |
| χ and ι, round function Rnd | `keccak_round` |
| Round constants RC | `keccak_round_constants` |
| Keccak-f[1600] | `keccak_f1600` |
| Sponge construction (Algorithm 8): absorbing | `keccak_absorb_once` |
| Sponge construction (Algorithm 8): squeezing | `keccak_squeeze_bytes` |
| Padding pad10*1 (Algorithm 9) | `keccak_absorb_padding` |
| SHA3-256, SHA3-512 | `sha3_256`, `sha3_512` in [`mod.rs`](mod.rs) |
| SHAKE128, SHAKE256 | `shake128`, `shake256` |

## Modeling choices

- **Bytes.** Messages and outputs consist of whole bytes. The state is a
  sequence of 25 lanes of 64 bits, where lane A[x, y] has index x + 5y. Its
  bytes are little-endian.
- **Suffix and padding.** The suffix byte holds the bits that the standard
  appends to the message, followed by the first bit of the padding: `0x06` for
  SHA-3 and `0x1f` for SHAKE. The last bit of the padding is `0x80` in the
  last byte of the block.
- **Last permutation.** `keccak_absorb_once` stops before the permutation that
  follows the last block. `keccak_squeeze_bytes` applies the permutation before
  each block of output, including the first.
- **Output length.** `shake128` and `shake256` return the first
  `output_length` bytes of the output.

[fips202]: https://doi.org/10.6028/NIST.FIPS.202
