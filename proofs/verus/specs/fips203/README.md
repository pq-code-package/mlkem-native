[//]: # (SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT)

# Verus specification of FIPS 203

These files define ML-KEM as in [FIPS 203][fips203], Algorithms 3 to 18 and the
input checks in Section 7. The names, the order of the steps and the line
numbers in the comments are those of the standard. [`algebra.rs`](../algebra.rs)
defines integers modulo q, polynomials and vectors, and
[`fips202/`](../fips202/README.md) the hash functions.

| FIPS 203 | Definition |
| --- | --- |
| BitRev7, ζ | `reverse_bits` with width 7, `mlkem_ntt_root` in [`algebra.rs`](../algebra.rs) |
| PRF, H, J, G, XOF (Section 4.1) | `PRF_eta`, `H`, `J`, `G`, `XOF` in [`hash.rs`](hash.rs) |
| Algorithms 3 and 4 | `BitsToBytes`, `BytesToBits` in [`encoding.rs`](encoding.rs) |
| Algorithms 5 and 6 | `ByteEncode_d`, `ByteDecode_d`; `ByteEncode_12`, `ByteDecode_12` for vectors |
| Compress, Decompress (Equations 4.7 and 4.8) | `Compress_d`, `Decompress_d` |
| Algorithm 7, SampleNTT | `SampleNTT` in [`sampling.rs`](sampling.rs) |
| Algorithm 8, SamplePolyCBD | `SamplePolyCBD_eta` |
| Algorithms 9 and 10, NTT and its inverse | `NTT`, `NTT_inverse` in [`ntt.rs`](ntt.rs) |
| Algorithms 11 and 12 | `MultiplyNTTs`, `BaseCaseMultiply` |
| Matrix and vector products (Section 2.4.7) | `matrix_vector_multiply`, `multiply_ntts_vector` |
| Algorithms 13 to 15, K-PKE | `K_PKE_KeyGen`, `K_PKE_Encrypt`, `K_PKE_Decrypt` in [`pke.rs`](pke.rs) |
| Algorithms 16 to 18, ML-KEM | `ML_KEM_KeyGen_internal`, `ML_KEM_Encaps_internal`, `ML_KEM_Decaps_internal` in [`mlkem.rs`](mlkem.rs) |
| Checks of keys (Sections 7.2 and 7.3) | `encapsulation_key_check`, `decapsulation_key_check` |

## Modeling choices

- **End of rejection sampling.** Algorithm 7 reads bytes until it has accepted
  256 coefficients. It is not proved that this happens for every seed.
  `SampleNTT_terminates` states it for one input, and `sampling_terminates` in
  [`pke.rs`](pke.rs) for all entries of the matrix. `SampleNTT` has no meaning
  otherwise, so the theorems assume that sampling ends.
- **NTT as a sum.** `NTT` and `NTT_inverse` are the sums that Algorithms 9 and
  10 compute, as in Equations 4.12 and 4.13. They do not contain the loops of
  these algorithms.
- **Integers.** An integer modulo 2^d is an `int` from 0 to 2^d - 1, and an
  integer modulo q is a `Zq`.
- **Parameters.** The rank k is the const generic `K`. The parameters η1, η2,
  du and dv are arguments; [`toplevel.rs`](../../toplevel.rs) lists their
  values for each parameter set.
- **Lengths.** The definitions do not check the lengths of their inputs. The
  theorems in `toplevel.rs` fix them through the array types of the code.
- **Random bytes.** Algorithms 19 to 21, which draw random bytes, are not
  defined. `keygen_correct` and `encaps_correct` in `toplevel.rs` state that
  the result is that of Algorithm 16 or 17 for some random bytes.
- **Opaque definitions.** `#[verifier::opaque]` hides the body of a definition
  from the solver until a proof reveals it. It does not change the meaning.

[fips203]: https://doi.org/10.6028/NIST.FIPS.203
