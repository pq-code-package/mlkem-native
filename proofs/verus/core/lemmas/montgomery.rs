// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The factor 2^16 of the Montgomery multiplication: in scalars, and in the
// polynomials that the base multiplication and the inverse NTT compute.

use crate::lemmas::algebra::*;
use crate::specs::algebra::*;
use crate::specs::fips203::ntt::*;
use vstd::prelude::*;

verus! {

// =============================================================================
// Scalars
// =============================================================================

pub(crate) open spec fn montgomery_radix() -> int {
    65536
}

/// 2^-16 modulo q
pub(crate) open spec fn montgomery_radix_inverse() -> int {
    169
}

/// `value` * 2^-16
pub(crate) open spec fn montgomery_decode(value: int) -> Zq {
    zq(value * montgomery_radix_inverse())
}

pub(crate) open spec fn montgomery_reduce_zq(value: Zq) -> Zq {
    zq_mul(value, zq(montgomery_radix_inverse()))
}

pub(crate) proof fn montgomery_decode_refines_zq(value: int)
    ensures
        montgomery_decode(value) == montgomery_reduce_zq(zq(value)),
{
    zq_mul_refines(value, montgomery_radix_inverse());
}

pub(crate) proof fn montgomery_decode_negates(value: int)
    ensures
        montgomery_decode(-value) == zq_sub(zq(0), montgomery_decode(value)),
{
    zq_sub_refines(0, value * montgomery_radix_inverse());
}

pub(crate) proof fn montgomery_decode_product(a: int, b: int)
    ensures
        montgomery_decode(a * b) == zq_mul(zq(a), montgomery_decode(b)),
{
    zq_mul_refines(a, b * montgomery_radix_inverse());
    assert(a * b * montgomery_radix_inverse() == a * (b * montgomery_radix_inverse()))
        by (nonlinear_arith);
}

/// What `montgomery_reduce` computes
pub(crate) proof fn montgomery_reduction_refines(input: int, quotient: int, multiple: int)
    requires
        quotient * montgomery_radix() == input - multiple * 3329,
    ensures
        zq(quotient) == montgomery_decode(input),
{
    assert(65536 * 169 == 1 + 3329 * 3327);
    assert(quotient == 3329 * (-multiple * 169 - quotient * 3327) + input * 169);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
        -multiple * 169 - quotient * 3327,
        input * 169,
        3329,
    );
}

// =============================================================================
// Polynomials
// =============================================================================

pub(crate) open spec fn polynomial_scale(f: Polynomial, factor: Zq) -> Polynomial {
    Polynomial { coefficients: Seq::new(256, |i: int| zq_mul(f.coefficients[i], factor)) }
}

pub(crate) open spec fn polynomial_to_montgomery(f: Polynomial) -> Polynomial {
    polynomial_scale(f, zq(montgomery_radix()))
}

/// The factor 2^-16 of the accumulated base product
pub(crate) open spec fn montgomery_decode_polynomial(f: Polynomial) -> Polynomial {
    polynomial_scale(f, zq(montgomery_radix_inverse()))
}

/// The inverse NTT of the code
pub(crate) open spec fn inverse_ntt_tomont(f_hat: Polynomial) -> Polynomial {
    polynomial_to_montgomery(NTT_inverse(f_hat))
}

pub(crate) open spec fn polyvec_to_montgomery<const K: usize>(f: PolyVec<K>) -> PolyVec<K> {
    PolyVec {
        polynomials: Seq::new(K as nat, |i: int| polynomial_to_montgomery(f.polynomials[i])),
    }
}

pub(crate) open spec fn montgomery_decode_vector<const K: usize>(f: PolyVec<K>) -> PolyVec<K> {
    PolyVec {
        polynomials: Seq::new(K as nat, |i: int| montgomery_decode_polynomial(f.polynomials[i])),
    }
}

pub(crate) open spec fn inverse_ntt_tomont_vector<const K: usize>(
    f_hat: PolyVec<K>,
) -> PolyVec<K> {
    PolyVec {
        polynomials: Seq::new(K as nat, |i: int| inverse_ntt_tomont(f_hat.polynomials[i])),
    }
}

/// The two factors cancel.
pub(crate) proof fn montgomery_encode_decode_polynomial(f: Polynomial)
    requires
        polynomial_reduced(f),
    ensures
        polynomial_to_montgomery(montgomery_decode_polynomial(f)) == f,
{
    let result = polynomial_to_montgomery(montgomery_decode_polynomial(f));
    assert forall|i: int| 0 <= i < 256 implies #[trigger] result.coefficients[i]
        == f.coefficients[i] by {
        let x = f.coefficients[i];
        zq_mul_associates(x, zq(montgomery_radix_inverse()), zq(montgomery_radix()));
        assert(zq_mul(zq(169), zq(65536)) == zq(1)) by (compute);
        zq_mul_one(x);
    }
    assert(result.coefficients =~= f.coefficients);
}

pub(crate) proof fn inverse_ntt_sum_scale(
    f_hat: Seq<Zq>,
    scaled: Seq<Zq>,
    parity: nat,
    count: nat,
    j: nat,
    factor: Zq,
)
    requires
        count <= 128,
        parity < 2,
        forall|i: int| 0 <= i < 256 ==> #[trigger] scaled[i] == zq_mul(f_hat[i], factor),
    ensures
        inverse_ntt_sum(scaled, parity, count, j)
            == zq_mul(inverse_ntt_sum(f_hat, parity, count, j), factor),
    decreases count,
{
    if count == 0 {
        zq_mul_refines(0, factor.residue);
    } else {
        let i = (count - 1) as nat;
        let x = f_hat[(2 * i + parity) as int];
        let y = zq_pow(inverse_ntt_point(i), j);
        inverse_ntt_sum_scale(f_hat, scaled, parity, i, j, factor);
        zq_mul_associates(x, factor, y);
        zq_mul_commutes(factor, y);
        zq_mul_associates(x, y, factor);
        zq_mul_distributes_add(inverse_ntt_sum(f_hat, parity, i, j), zq_mul(x, y), factor);
    }
}

/// 2^16 / 128 = 512
pub(crate) proof fn inverse_ntt_tomont_coefficient(f_hat: Polynomial, k: int)
    requires
        0 <= k < 256,
    ensures
        inverse_ntt_tomont(f_hat).coefficients[k] == zq_mul(
            inverse_ntt_sum(f_hat.coefficients, (k % 2) as nat, 128, (k / 2) as nat),
            zq(512),
        ),
{
    zq_mul_associates(
        inverse_ntt_sum(f_hat.coefficients, (k % 2) as nat, 128, (k / 2) as nat),
        zq(3303),
        zq(65536),
    );
    assert(zq_mul(zq(3303), zq(65536)) == zq(512)) by (compute);
}

/// The inverse NTT of the code cancels the factor of the base multiplication.
pub(crate) proof fn inverse_ntt_tomont_decoded_refines_fips(f_hat: Polynomial)
    ensures
        inverse_ntt_tomont(montgomery_decode_polynomial(f_hat)) == NTT_inverse(f_hat),
{
    let g = montgomery_decode_polynomial(f_hat);
    let result = inverse_ntt_tomont(g);
    assert forall|k: int| 0 <= k < 256 implies #[trigger] result.coefficients[k]
        == NTT_inverse(f_hat).coefficients[k] by {
        let parity = (k % 2) as nat;
        let j = (k / 2) as nat;
        inverse_ntt_sum_scale(f_hat.coefficients, g.coefficients, parity, 128, j, zq(169));
        inverse_ntt_tomont_coefficient(g, k);
        zq_mul_associates(
            inverse_ntt_sum(f_hat.coefficients, parity, 128, j),
            zq(169),
            zq(512),
        );
        assert(zq_mul(zq(169), zq(512)) == zq(3303)) by (compute);
    }
    assert(result.coefficients =~= NTT_inverse(f_hat).coefficients);
}

} // verus!
