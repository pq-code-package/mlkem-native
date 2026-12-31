// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Lemmas for indcpa.rs.
//
// The base multiplication in NTT domain agrees with FIPS 203, up to a factor
// 2^-16 from the Montgomery reductions. Key generation cancels it with
// `polyvec_tomont`, encryption and decryption with the inverse NTT, which
// multiplies by 2^16.

use crate::lemmas::basemul::*;
use crate::lemmas::hash::*;
use crate::lemmas::montgomery::*;
use crate::lemmas::packing::*;
use crate::lemmas::views::*;
use crate::poly::Poly;
use crate::specs::algebra::*;
use crate::specs::fips203::encoding::*;
use crate::specs::fips203::hash::*;
use crate::specs::fips203::ntt::*;
use crate::specs::fips203::pke::*;
use crate::specs::fips203::sampling::*;
use vstd::prelude::*;

verus! {

// =============================================================================
// The definitions of K-PKE
// =============================================================================

// With the definitions open, the proofs for ML-KEM take too long. Hence, they
// are opaque, and used through these lemmas.

pub(crate) proof fn kpke_keygen_definition<const K: usize>(d: Seq<u8>, eta1: nat)
    ensures
        K_PKE_KeyGen::<K>(d, eta1) == ({
            let (rho, sigma) = G(d + seq![K as u8]);
            let s_hat = ntt_vector(sample_noise::<K>(sigma, 0, eta1));
            let e_hat = ntt_vector(sample_noise::<K>(sigma, K as nat, eta1));
            let t_hat = add_vectors(
                matrix_vector_multiply(sample_matrix::<K>(rho), s_hat),
                e_hat,
            );
            (ByteEncode_12(t_hat) + rho, ByteEncode_12(s_hat))
        }),
{
    reveal(K_PKE_KeyGen);
}

/// The encapsulation key ends with the seed of the matrix.
pub(crate) proof fn kpke_keygen_seed<const K: usize>(d: Seq<u8>, eta1: nat)
    ensures
        ek_seed::<K>(K_PKE_KeyGen::<K>(d, eta1).0) == keygen_seed::<K>(d),
{
    reveal(K_PKE_KeyGen);
    let (rho, sigma) = G(d + seq![K as u8]);
    let t_hat = add_vectors(
        matrix_vector_multiply(
            sample_matrix::<K>(rho),
            ntt_vector(sample_noise::<K>(sigma, 0, eta1)),
        ),
        ntt_vector(sample_noise::<K>(sigma, K as nat, eta1)),
    );
    hash_len(d + seq![K as u8]);
    byte_encode_12_len(t_hat);
    assert(ek_seed::<K>(ByteEncode_12(t_hat) + rho) =~= rho);
}

pub(crate) proof fn byte_encode_12_len<const K: usize>(f: PolyVec<K>)
    requires
        f.valid(),
    ensures
        ByteEncode_12(f).len() == 384 * K,
{
    let F = f.polynomials.map_values(|p: Polynomial| residues(p));
    assert forall|i: int| 0 <= i < F.len() implies #[trigger] F[i].len() == 256 by {
        assert(f.polynomials[i].valid());
    }
    encode_vector_element(F, 12, K as int);
    assert(K * (32 * 12) == 384 * K) by (nonlinear_arith);
}

pub(crate) proof fn kpke_encrypt_definition<const K: usize>(
    ek: Seq<u8>,
    m: Seq<u8>,
    r: Seq<u8>,
    eta1: nat,
    eta2: nat,
    du: nat,
    dv: nat,
)
    ensures
        K_PKE_Encrypt::<K>(ek, m, r, eta1, eta2, du, dv) == ({
            let t_hat = ByteDecode_12::<K>(ek.subrange(0, 384 * K));
            let A_hat = sample_matrix::<K>(ek_seed::<K>(ek));
            let y_hat = ntt_vector(sample_noise::<K>(r, 0, eta1));
            let e1 = sample_noise::<K>(r, K as nat, eta2);
            let e2 = SamplePolyCBD_eta(PRF_eta(r, (2 * K) as u8, eta2), eta2);
            let u = add_vectors(
                inverse_ntt_vector(matrix_vector_multiply(transpose(A_hat), y_hat)),
                e1,
            );
            let v = polynomial_add(
                polynomial_add(NTT_inverse(multiply_ntts_vector(t_hat, y_hat)), e2),
                decompress_polynomial(ByteDecode_d(m, 1), 1),
            );
            encode_vector(compress_vector(u, du), du)
                + ByteEncode_d(compress_polynomial(v, dv), dv)
        }),
{
    reveal(K_PKE_Encrypt);
}

pub(crate) proof fn kpke_decrypt_definition<const K: usize>(
    dk: Seq<u8>,
    c: Seq<u8>,
    du: nat,
    dv: nat,
)
    ensures
        K_PKE_Decrypt::<K>(dk, c, du, dv) == ({
            let c1 = c.subrange(0, 32 * (du * K));
            let c2 = c.subrange(32 * (du * K), 32 * (du * K + dv));
            let u = decompress_vector::<K>(decode_vector(c1, du, K as nat), du);
            let v = decompress_polynomial(ByteDecode_d(c2, dv), dv);
            let w = polynomial_sub(
                v,
                NTT_inverse(multiply_ntts_vector(ByteDecode_12::<K>(dk), ntt_vector(u))),
            );
            ByteEncode_d(compress_polynomial(w, 1), 1)
        }),
{
    reveal(K_PKE_Decrypt);
}

// =============================================================================
// Base multiplication
// =============================================================================

/// `poly_tomont` cancels the factor of the base multiplication.
pub(crate) proof fn matrix_product_tomont<const K: usize>(A: NttMatrix<K>, u: PolyVec<K>)
    ensures
        polyvec_to_montgomery(montgomery_decode_vector(matrix_vector_multiply(A, u)))
            == matrix_vector_multiply(A, u),
{
    let product = matrix_vector_multiply(A, u);
    let result = polyvec_to_montgomery(montgomery_decode_vector(product));
    assert forall|i: int| 0 <= i < K implies #[trigger] result.polynomials[i]
        == product.polynomials[i] by {
        montgomery_encode_decode_polynomial(product.polynomials[i]);
    }
    assert(result.polynomials =~= product.polynomials);
}

/// The inverse NTT cancels the factor of the base multiplication.
pub(crate) proof fn matrix_product_invntt<const K: usize>(A: NttMatrix<K>, u: PolyVec<K>)
    ensures
        inverse_ntt_tomont_vector(montgomery_decode_vector(matrix_vector_multiply(A, u)))
            == inverse_ntt_vector(matrix_vector_multiply(A, u)),
{
    let product = matrix_vector_multiply(A, u);
    let result = inverse_ntt_tomont_vector(montgomery_decode_vector(product));
    assert forall|i: int| 0 <= i < K implies #[trigger] result.polynomials[i]
        == inverse_ntt_vector(product).polynomials[i] by {
        inverse_ntt_tomont_decoded_refines_fips(product.polynomials[i]);
    }
    assert(result.polynomials =~= inverse_ntt_vector(product).polynomials);
}

/// `p` is the noise polynomial that FIPS 203 samples for this nonce.
pub(crate) open spec fn noise_sampled(p: Poly, seed: Seq<u8>, nonce: int, eta: nat) -> bool {
    &&& poly_view(p) == SamplePolyCBD_eta(PRF_eta(seed, nonce as u8, eta), eta)
    &&& poly_abs_bound(p, eta as int + 1)
}

/// Polynomials sampled one by one, with consecutive nonces, are the noise
/// vector of FIPS 203.
pub(crate) proof fn noise_vector_refines<const K: usize>(
    v: Seq<Poly>,
    seed: Seq<u8>,
    first_nonce: nat,
    eta: nat,
)
    requires
        v.len() == K,
        forall|i: int| 0 <= i < K ==> noise_sampled(#[trigger] v[i], seed, first_nonce + i, eta),
    ensures
        polyvec_view::<K>(v) == sample_noise::<K>(seed, first_nonce, eta),
        polyvec_abs_bound(v, eta as int + 1),
{
    assert(polyvec_view::<K>(v).polynomials
        =~= sample_noise::<K>(seed, first_nonce, eta).polynomials);
}

} // verus!
