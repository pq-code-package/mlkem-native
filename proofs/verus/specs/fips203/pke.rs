// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// FIPS 203, Section 5: the component scheme K-PKE.

use crate::specs::algebra::*;
use crate::specs::fips203::encoding::*;
use crate::specs::fips203::hash::{G, PRF_eta};
use crate::specs::fips203::ntt::*;
use crate::specs::fips203::sampling::*;
use vstd::prelude::*;

verus! {

/// The input ρ‖j‖i of SampleNTT for the entry Â[i, j]
pub open spec fn entry_seed(rho: Seq<u8>, i: int, j: int) -> Seq<u8> {
    rho + seq![j as u8, i as u8]
}

/// The loop for Â in Algorithms 13 (Lines 3-7) and 14 (Lines 4-8)
pub open spec fn sample_matrix<const K: usize>(rho: Seq<u8>) -> NttMatrix<K> {
    NttMatrix {
        rows: Seq::new(
            K as nat,
            |i: int| PolyVec {
                polynomials: Seq::new(K as nat, |j: int| SampleNTT(entry_seed(rho, i, j))),
            },
        ),
    }
}

/// Whether Algorithm 7 ends for each entry of Â
///
/// SampleNTT reads from an endless stream and rejects each candidate with
/// probability 767/4096. FIPS 203 sets no limit on the number of bytes. No seed
/// is known for which sampling does not end, but it is not proved that there is
/// none. The code would not return for such a seed, and ML-KEM would not be
/// defined. Hence, the theorems have to exclude it.
pub open spec fn sampling_terminates<const K: usize>(rho: Seq<u8>) -> bool {
    forall|i: int, j: int| 0 <= i < K && 0 <= j < K ==>
        SampleNTT_terminates(#[trigger] entry_seed(rho, i, j))
}

/// The seed ρ that key generation derives from d (Algorithm 13, Line 1)
pub open spec fn keygen_seed<const K: usize>(d: Seq<u8>) -> Seq<u8> {
    G(d + seq![K as u8]).0
}

/// The seed ρ in an encapsulation key (Algorithm 14, Line 3)
pub open spec fn ek_seed<const K: usize>(ek_PKE: Seq<u8>) -> Seq<u8> {
    ek_PKE.subrange(384 * K, 384 * K + 32)
}

/// The loops for s, e, y and e1, where the counter N starts at `N`
pub open spec fn sample_noise<const K: usize>(seed: Seq<u8>, N: nat, eta: nat) -> PolyVec<K> {
    PolyVec {
        polynomials: Seq::new(
            K as nat,
            |i: int| SamplePolyCBD_eta(PRF_eta(seed, (N + i) as u8, eta), eta),
        ),
    }
}

// The following functions are opaque to keep the proofs fast; this does not
// change their meaning.

/// Algorithm 13. Returns (ek_PKE, dk_PKE).
#[verifier::opaque]
pub open spec fn K_PKE_KeyGen<const K: usize>(d: Seq<u8>, eta1: nat) -> (Seq<u8>, Seq<u8>) {
    let (rho, sigma) = G(d + seq![K as u8]);  // Line 1
    let A_hat = sample_matrix::<K>(rho);  // Lines 3-7
    let s = sample_noise::<K>(sigma, 0, eta1);  // Lines 8-11
    let e = sample_noise::<K>(sigma, K as nat, eta1);  // Lines 12-15
    let s_hat = ntt_vector(s);  // Line 16
    let e_hat = ntt_vector(e);  // Line 17
    let t_hat = add_vectors(matrix_vector_multiply(A_hat, s_hat), e_hat);  // Line 18
    let ek_PKE = ByteEncode_12(t_hat) + rho;  // Line 19
    let dk_PKE = ByteEncode_12(s_hat);  // Line 20
    (ek_PKE, dk_PKE)
}

/// Algorithm 14
#[verifier::opaque]
pub open spec fn K_PKE_Encrypt<const K: usize>(
    ek_PKE: Seq<u8>,
    m: Seq<u8>,
    r: Seq<u8>,
    eta1: nat,
    eta2: nat,
    du: nat,
    dv: nat,
) -> Seq<u8> {
    let t_hat = ByteDecode_12::<K>(ek_PKE.subrange(0, 384 * K));  // Line 2
    let rho = ek_seed::<K>(ek_PKE);  // Line 3
    let A_hat = sample_matrix::<K>(rho);  // Lines 4-8
    let y = sample_noise::<K>(r, 0, eta1);  // Lines 9-12
    let e1 = sample_noise::<K>(r, K as nat, eta2);  // Lines 13-16
    let e2 = SamplePolyCBD_eta(PRF_eta(r, (2 * K) as u8, eta2), eta2);  // Line 17
    let y_hat = ntt_vector(y);  // Line 18
    let u = add_vectors(  // Line 19
        inverse_ntt_vector(matrix_vector_multiply(transpose(A_hat), y_hat)),
        e1,
    );
    let mu = decompress_polynomial(ByteDecode_d(m, 1), 1);  // Line 20
    let v = polynomial_add(  // Line 21
        polynomial_add(NTT_inverse(multiply_ntts_vector(t_hat, y_hat)), e2),
        mu,
    );
    let c1 = encode_vector(compress_vector(u, du), du);  // Line 22
    let c2 = ByteEncode_d(compress_polynomial(v, dv), dv);  // Line 23
    c1 + c2
}

/// Algorithm 15
#[verifier::opaque]
pub open spec fn K_PKE_Decrypt<const K: usize>(
    dk_PKE: Seq<u8>,
    c: Seq<u8>,
    du: nat,
    dv: nat,
) -> Seq<u8> {
    let c1 = c.subrange(0, 32 * (du * K));  // Line 1
    let c2 = c.subrange(32 * (du * K), 32 * (du * K + dv));  // Line 2
    let u = decompress_vector::<K>(decode_vector(c1, du, K as nat), du);  // Line 3
    let v = decompress_polynomial(ByteDecode_d(c2, dv), dv);  // Line 4
    let s_hat = ByteDecode_12::<K>(dk_PKE);  // Line 5
    let w = polynomial_sub(  // Line 6
        v,
        NTT_inverse(multiply_ntts_vector(s_hat, ntt_vector(u))),
    );
    ByteEncode_d(compress_polynomial(w, 1), 1)  // Line 7
}

} // verus!
