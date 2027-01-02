// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// From polynomials to vectors of polynomials: poly_k.rs applies the functions
// for polynomials to each element of a vector. Also, the noise polynomials.

use crate::assumptions::backend;
use crate::lemmas::montgomery::*;
use crate::lemmas::ntt_order::*;
use crate::lemmas::packing::*;
use crate::lemmas::sponge::*;
use crate::lemmas::views::*;
use crate::poly::Poly;
use crate::specs::algebra::*;
use crate::specs::fips202::*;
use crate::specs::fips202::keccak::*;
use crate::specs::fips203::encoding::*;
use crate::specs::fips203::hash::*;
use crate::specs::fips203::ntt::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::prelude::*;

verus! {

// =============================================================================
// The order of coefficients
// =============================================================================

/// Both views have the same coefficients, in different places.
proof fn ntt_view_coefficient(p: Poly, index: int)
    requires
        0 <= index < 256,
    ensures
        0 <= ntt_slot(backend::custom_ntt_order(), index) < 256,
        poly_ntt_view(p).coefficients[index]
            == poly_view(p).coefficients[ntt_slot(backend::custom_ntt_order(), index)],
{
    reveal(polynomial_from_ntt_order);
}

pub(crate) proof fn same_ntt_view(p: Poly, q: Poly)
    requires
        poly_view(p) == poly_view(q),
    ensures
        poly_ntt_view(p) == poly_ntt_view(q),
{
    poly_view_valid(p);
    poly_view_valid(q);
    assert forall|i: int| 0 <= i < 256 implies poly_ntt_view(p).coefficients[i]
        == poly_ntt_view(q).coefficients[i] by {
        ntt_view_coefficient(p, i);
        ntt_view_coefficient(q, i);
    }
    assert(poly_ntt_view(p).coefficients =~= poly_ntt_view(q).coefficients);
}

pub(crate) proof fn sum_in_ntt_domain(p: Poly, q: Poly, sum: Poly)
    requires
        poly_view(sum) == polynomial_add(poly_view(p), poly_view(q)),
    ensures
        poly_ntt_view(sum) == polynomial_add(poly_ntt_view(p), poly_ntt_view(q)),
{
    let expected = polynomial_add(poly_ntt_view(p), poly_ntt_view(q));
    poly_view_valid(p);
    poly_view_valid(q);
    poly_view_valid(sum);
    assert forall|i: int| 0 <= i < 256 implies #[trigger] poly_ntt_view(sum).coefficients[i]
        == expected.coefficients[i] by {
        ntt_view_coefficient(p, i);
        ntt_view_coefficient(q, i);
        ntt_view_coefficient(sum, i);
    }
    assert(poly_ntt_view(sum).coefficients =~= expected.coefficients);
}

pub(crate) proof fn tomont_in_ntt_domain(p: Poly, q: Poly)
    requires
        poly_view(q) == polynomial_to_montgomery(poly_view(p)),
    ensures
        poly_ntt_view(q) == polynomial_to_montgomery(poly_ntt_view(p)),
{
    let expected = polynomial_to_montgomery(poly_ntt_view(p));
    poly_view_valid(p);
    poly_view_valid(q);
    assert forall|i: int| 0 <= i < 256 implies #[trigger] poly_ntt_view(q).coefficients[i]
        == expected.coefficients[i] by {
        ntt_view_coefficient(p, i);
        ntt_view_coefficient(q, i);
    }
    assert(poly_ntt_view(q).coefficients =~= expected.coefficients);
}

// =============================================================================
// Encodings of vectors
// =============================================================================

/// The encodings of the first `count` elements are written.
pub(crate) open spec fn encode_vector_progress(
    r: Seq<u8>,
    F: Seq<Seq<int>>,
    d: nat,
    count: int,
) -> bool {
    forall|k: int| 0 <= k < count ==>
        r.subrange(k * (32 * d), k * (32 * d) + 32 * d) == ByteEncode_d(#[trigger] F[k], d)
}

/// Element `i` is written, as by `chunk_mut`.
pub(crate) proof fn encode_vector_step(
    before: Seq<u8>,
    after: Seq<u8>,
    F: Seq<Seq<int>>,
    d: nat,
    i: int,
)
    requires
        0 <= i < F.len(),
        F[i].len() == 256,
        i * (32 * d) + 32 * d <= before.len(),
        encode_vector_progress(before, F, d, i),
        after == before.subrange(0, i * (32 * d)) + ByteEncode_d(F[i], d)
            + before.subrange(i * (32 * d) + 32 * d, before.len() as int),
    ensures
        encode_vector_progress(after, F, d, i + 1),
{
    let w = (32 * d) as int;
    encode_len(F[i], d);
    assert(0 <= i * w) by (nonlinear_arith)
        requires
            0 <= i,
            0 <= w,
    ;
    assert forall|k: int| 0 <= k < i + 1 implies
        after.subrange(k * w, k * w + w) == ByteEncode_d(#[trigger] F[k], d) by {
        if k < i {
            assert(0 <= k * w && k * w + w <= i * w) by (nonlinear_arith)
                requires
                    0 <= k < i,
                    0 <= w,
            ;
            assert(after.subrange(k * w, k * w + w) =~= before.subrange(k * w, k * w + w));
        } else {
            assert(after.subrange(k * w, k * w + w) =~= ByteEncode_d(F[k], d));
        }
    }
}

pub(crate) proof fn encode_vector_refines(r: Seq<u8>, F: Seq<Seq<int>>, d: nat)
    requires
        0 < d,
        forall|k: int| 0 <= k < F.len() ==> #[trigger] F[k].len() == 256,
        r.len() == F.len() * (32 * d),
        encode_vector_progress(r, F, d, F.len() as int),
    ensures
        r == encode_vector(F, d),
{
    let w = (32 * d) as int;
    encode_vector_element(F, d, F.len() as int);
    assert forall|m: int| 0 <= m < r.len() implies r[m] == encode_vector(F, d)[m] by {
        let k = m / w;
        lemma_fundamental_div_mod(m, w);
        assert(0 <= k < F.len() && k * w == w * k) by (nonlinear_arith)
            requires
                0 < w,
                0 <= m < F.len() * w,
                m == w * k + m % w,
                0 <= m % w < w,
        ;
        encode_vector_element(F, d, k);
        assert(r[m] == r.subrange(k * w, k * w + w)[m - k * w]);
        assert(encode_vector(F, d)[m] == encode_vector(F, d).subrange(k * w, k * w + w)[m - k
            * w]);
        assert(r.subrange(k * w, k * w + w) == ByteEncode_d(F[k], d));
    }
    assert(r =~= encode_vector(F, d));
}

// =============================================================================
// Vectors, element by element
// =============================================================================

pub(crate) proof fn polyvec_decompress_refines<const K: usize>(
    v: Seq<Poly>,
    input: Seq<u8>,
    d: nat,
)
    requires
        forall|k: int| 0 <= k < K ==> poly_view(#[trigger] v[k]) == decompress_polynomial(
            ByteDecode_d(input.subrange(k * (32 * d), k * (32 * d) + 32 * d), d),
            d,
        ),
    ensures
        polyvec_view::<K>(v) == decompress_vector::<K>(decode_vector(input, d, K as nat), d),
{
    let expected = decompress_vector::<K>(decode_vector(input, d, K as nat), d);
    assert forall|k: int| 0 <= k < K implies
        #[trigger] polyvec_view::<K>(v).polynomials[k] == expected.polynomials[k] by {
        assert(polyvec_view::<K>(v).polynomials[k] == poly_view(v[k]));
    }
    assert(polyvec_view::<K>(v).polynomials =~= expected.polynomials);
}

pub(crate) proof fn polyvec_frombytes_refines<const K: usize>(v: Seq<Poly>, input: Seq<u8>)
    requires
        forall|k: int| 0 <= k < K ==> poly_ntt_view(#[trigger] v[k]) == polynomial_from_ints(
            ByteDecode_d(input.subrange(k * 384, k * 384 + 384), 12),
        ),
    ensures
        polyvec_ntt_view::<K>(v) == ByteDecode_12::<K>(input),
{
    let expected = ByteDecode_12::<K>(input);
    assert forall|k: int| 0 <= k < K implies
        #[trigger] polyvec_ntt_view::<K>(v).polynomials[k] == expected.polynomials[k] by {
        assert(polyvec_ntt_view::<K>(v).polynomials[k] == poly_ntt_view(v[k]));
    }
    assert(polyvec_ntt_view::<K>(v).polynomials =~= expected.polynomials);
}

pub(crate) proof fn polyvec_ntt_refines<const K: usize>(before: Seq<Poly>, after: Seq<Poly>)
    requires
        forall|k: int| 0 <= k < K ==> poly_ntt_view(#[trigger] after[k])
            == NTT(poly_view(before[k])),
    ensures
        polyvec_ntt_view::<K>(after) == ntt_vector(polyvec_view::<K>(before)),
{
    assert(polyvec_ntt_view::<K>(after).polynomials
        =~= ntt_vector(polyvec_view::<K>(before)).polynomials);
}

pub(crate) proof fn polyvec_invntt_refines<const K: usize>(before: Seq<Poly>, after: Seq<Poly>)
    requires
        forall|k: int| 0 <= k < K ==> poly_view(#[trigger] after[k])
            == inverse_ntt_tomont(poly_ntt_view(before[k])),
    ensures
        polyvec_view::<K>(after) == inverse_ntt_tomont_vector(polyvec_ntt_view::<K>(before)),
{
    assert(polyvec_view::<K>(after).polynomials
        =~= inverse_ntt_tomont_vector(polyvec_ntt_view::<K>(before)).polynomials);
}

pub(crate) proof fn polyvec_reduce_refines<const K: usize>(before: Seq<Poly>, after: Seq<Poly>)
    requires
        forall|k: int| 0 <= k < K ==> poly_view(#[trigger] after[k]) == poly_view(before[k]),
    ensures
        polyvec_view::<K>(after) == polyvec_view::<K>(before),
        polyvec_ntt_view::<K>(after) == polyvec_ntt_view::<K>(before),
{
    assert forall|k: int| 0 <= k < K implies
        poly_ntt_view(#[trigger] after[k]) == poly_ntt_view(before[k]) by {
        same_ntt_view(after[k], before[k]);
    }
    assert(polyvec_view::<K>(after).polynomials =~= polyvec_view::<K>(before).polynomials);
    assert(polyvec_ntt_view::<K>(after).polynomials
        =~= polyvec_ntt_view::<K>(before).polynomials);
}

pub(crate) proof fn polyvec_add_refines<const K: usize>(
    before: Seq<Poly>,
    b: Seq<Poly>,
    after: Seq<Poly>,
)
    requires
        forall|k: int| 0 <= k < K ==> poly_view(#[trigger] after[k])
            == polynomial_add(poly_view(before[k]), poly_view(b[k])),
    ensures
        polyvec_view::<K>(after)
            == add_vectors(polyvec_view::<K>(before), polyvec_view::<K>(b)),
        polyvec_ntt_view::<K>(after)
            == add_vectors(polyvec_ntt_view::<K>(before), polyvec_ntt_view::<K>(b)),
{
    assert forall|k: int| 0 <= k < K implies poly_ntt_view(#[trigger] after[k])
        == polynomial_add(poly_ntt_view(before[k]), poly_ntt_view(b[k])) by {
        sum_in_ntt_domain(before[k], b[k], after[k]);
    }
    assert(polyvec_view::<K>(after).polynomials
        =~= add_vectors(polyvec_view::<K>(before), polyvec_view::<K>(b)).polynomials);
    assert(polyvec_ntt_view::<K>(after).polynomials
        =~= add_vectors(polyvec_ntt_view::<K>(before), polyvec_ntt_view::<K>(b)).polynomials);
}

pub(crate) proof fn polyvec_tomont_refines<const K: usize>(before: Seq<Poly>, after: Seq<Poly>)
    requires
        before.len() == K,
        forall|k: int| 0 <= k < K ==> poly_view(#[trigger] after[k])
            == polynomial_to_montgomery(poly_view(before[k])),
    ensures
        polyvec_view::<K>(after) == polyvec_to_montgomery(polyvec_view::<K>(before)),
        polyvec_ntt_view::<K>(after) == polyvec_to_montgomery(polyvec_ntt_view::<K>(before)),
{
    let normal = polyvec_view::<K>(before);
    let ntt = polyvec_ntt_view::<K>(before);
    polyvec_view_valid::<K>(before);
    assert forall|k: int| 0 <= k < K implies {
        &&& polyvec_view::<K>(after).polynomials[k]
            == polyvec_to_montgomery(normal).polynomials[k]
        &&& polyvec_ntt_view::<K>(after).polynomials[k]
            == polyvec_to_montgomery(ntt).polynomials[k]
    } by {
        assert(poly_view(after[k]) == polynomial_to_montgomery(poly_view(before[k])));
        tomont_in_ntt_domain(before[k], after[k]);
    }
    assert(polyvec_view::<K>(after).polynomials
        =~= polyvec_to_montgomery(normal).polynomials);
    assert(polyvec_ntt_view::<K>(after).polynomials
        =~= polyvec_to_montgomery(ntt).polynomials);
}

// =============================================================================
// Noise
// =============================================================================

/// `key` starts with the 33 bytes of input for the PRF.
pub(crate) open spec fn prf_key(key: Seq<u8>, seed: Seq<u8>, nonce: u8) -> bool {
    &&& 33 <= key.len()
    &&& key.subrange(0, 32) == seed
    &&& key[32] == nonce
}

/// The beginning of the PRF output for a larger eta is the PRF output for a
/// smaller one.
pub(crate) proof fn prf_eta_prefix(
    key: Seq<u8>,
    seed: Seq<u8>,
    nonce: u8,
    short: nat,
    long: nat,
)
    requires
        prf_key(key, seed, nonce),
        short <= long,
    ensures
        key.subrange(0, 33) == seed + seq![nonce],
        shake256(key.subrange(0, 33), 64 * long) == PRF_eta(seed, nonce, long),
        shake256(key.subrange(0, 33), 64 * long).subrange(0, 64 * short as int)
            == PRF_eta(seed, nonce, short),
{
    let input = seed + seq![nonce];
    assert(key.subrange(0, 33) =~= input) by {
        assert forall|i: int| 0 <= i < 32 implies key[i] == seed[i] by {
            assert(key.subrange(0, 32)[i] == key[i]);
        }
    }
    keccak_absorb_once_len(input, 136, 0x1f);
    keccak_squeeze_bytes_prefix(
        keccak_absorb_once(input, 136, 0x1f), 136, 64 * short, 64 * long,
    );
}

} // verus!
