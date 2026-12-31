// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Lemmas for the scalar product in NTT domain in poly_k.rs, for the portable
// and for the native version.
//
// Both add up one product per component of the vectors and multiply the sum by
// 2^-16. The AVX2 version works on the custom order of coefficients, and
// subtracts the cached products of every other pair, as the AVX2 mulcache lacks
// their minus sign.

use crate::assumptions::{backend, hol_light::*};
use crate::lemmas::algebra::*;
use crate::lemmas::bounds::*;
use crate::lemmas::hol_light_ntt::*;
use crate::lemmas::montgomery::*;
use crate::lemmas::mulcache::*;
use crate::lemmas::ntt_order::*;
use crate::lemmas::views::*;
use crate::poly::{Poly, PolyMulcache};
use crate::specs::algebra::*;
use crate::specs::fips203::ntt::*;
use vstd::prelude::*;

verus! {

// =============================================================================
// The sum of products
// =============================================================================

/// `low` and `high` represent the coefficients of the product of the `pair`-th
/// pairs of coefficients of `a` and `b`.
pub(crate) open spec fn basemul_term(
    a: Polynomial,
    b: Polynomial,
    pair: nat,
    low: int,
    high: int,
) -> bool {
    let product = MultiplyNTTs(a, b).coefficients;
    zq(low) == product[2 * pair as int] && zq(high) == product[2 * pair as int + 1]
}

/// `low` and `high` represent the sum of the first `count` products.
pub(crate) open spec fn basemul_sum<const K: usize>(
    a: PolyVec<K>,
    b: PolyVec<K>,
    pair: nat,
    count: nat,
    low: int,
    high: int,
) -> bool {
    let sum = multiply_ntts_vector_prefix(a, b, count).coefficients;
    zq(low) == sum[2 * pair as int] && zq(high) == sum[2 * pair as int + 1]
}

proof fn basemul_term_from(
    a: Polynomial,
    b: Polynomial,
    pair: nat,
    a0: int,
    a1: int,
    b0: int,
    b1: int,
    cached: int,
)
    requires
        zq(a0) == a.coefficients[(2 * pair) as int],
        zq(a1) == a.coefficients[(2 * pair + 1) as int],
        zq(b0) == b.coefficients[(2 * pair) as int],
        zq(b1) == b.coefficients[(2 * pair + 1) as int],
        zq(cached) == cached_product(b, pair),
        pair < 128,
    ensures
        basemul_term(a, b, pair, a1 * cached + a0 * b0, a0 * b1 + a1 * b0),
{
    zq_mul_refines(a1, cached);
    zq_mul_refines(a0, b0);
    zq_mul_refines(a0, b1);
    zq_mul_refines(a1, b0);
    zq_mul_associates(zq(a1), zq(b1), pair_gamma(pair));
    zq_add_refines(a0 * b0, a1 * cached);
    zq_add_refines(a0 * b1, a1 * b0);
    assert((2 * pair) / 2 == pair && (2 * pair + 1) / 2 == pair);
}

proof fn basemul_sum_step<const K: usize>(
    a: PolyVec<K>,
    b: PolyVec<K>,
    pair: nat,
    count: nat,
    old_low: int,
    old_high: int,
    low: int,
    high: int,
)
    requires
        b.valid(),
        pair < 128,
        count < K,
        basemul_sum(a, b, pair, count, old_low, old_high),
        basemul_term(
            a.polynomials[count as int],
            b.polynomials[count as int],
            pair,
            low,
            high,
        ),
    ensures
        basemul_sum(a, b, pair, count + 1, old_low + low, old_high + high),
{
    zq_add_refines(old_low, low);
    zq_add_refines(old_high, high);
}

/// The scalar product, times 2^-16
pub(crate) open spec fn basemul_result<const K: usize>(a: PolyVec<K>, b: PolyVec<K>) -> Polynomial {
    montgomery_decode_polynomial(multiply_ntts_vector(a, b))
}

/// The two coefficients of the result, from the sum of all products.
pub(crate) proof fn basemul_output<const K: usize>(
    a: PolyVec<K>,
    b: PolyVec<K>,
    pair: nat,
    low: int,
    high: int,
)
    requires
        a.valid(),
        b.valid(),
        pair < 128,
        basemul_sum(a, b, pair, K as nat, low, high),
    ensures
        ({
            let r = basemul_result(a, b).coefficients;
            &&& montgomery_decode(low) == r[(2 * pair) as int]
            &&& montgomery_decode(high) == r[(2 * pair + 1) as int]
        }),
{
    montgomery_decode_refines_zq(low);
    montgomery_decode_refines_zq(high);
    assert((2 * pair) / 2 == pair && (2 * pair + 1) / 2 == pair);
}

pub(crate) open spec fn same_pair(r: Polynomial, s: Polynomial, pair: nat) -> bool {
    &&& r.coefficients[(2 * pair) as int] == s.coefficients[(2 * pair) as int]
    &&& r.coefficients[(2 * pair + 1) as int]
        == s.coefficients[(2 * pair + 1) as int]
}

/// A polynomial in NTT domain is the scalar product if all pairs of
/// coefficients are.
pub(crate) proof fn basemul_from_pairs<const K: usize>(
    r: Polynomial,
    a: PolyVec<K>,
    b: PolyVec<K>,
)
    requires
        r.valid(),
        a.valid(),
        b.valid(),
        forall|pair: nat| pair < 128 ==>
            #[trigger] same_pair(r, basemul_result(a, b), pair),
    ensures
        r == basemul_result(a, b),
{
    let s = basemul_result(a, b);
    assert forall|i: int| 0 <= i < 256 implies r.coefficients[i]
        == s.coefficients[i] by {
        let pair = (i / 2) as nat;
        assert(same_pair(r, s, pair));
        assert(i == 2 * pair || i == 2 * pair + 1);
    }
    assert(r.coefficients =~= s.coefficients);
}

// =============================================================================
// Portable version
// =============================================================================

/// One iteration of the inner loop of `polyvec_basemul_acc_montgomery_cached_c`.
pub(crate) proof fn basemul_c_step<const K: usize>(
    a: Seq<Poly>,
    b: Seq<Poly>,
    cache: PolyMulcache,
    pair: nat,
    k: nat,
    low: int,
    high: int,
)
    requires
        !backend::custom_ntt_order(),
        a.len() == K,
        b.len() == K,
        pair < 128,
        k < K <= 4,
        polyvec_bound(a, 0, 4096),
        mulcache_represents(false, cache.coeffs@, poly_ntt_view(b[k as int])),
        basemul_sum(
            polyvec_ntt_view::<K>(a),
            polyvec_ntt_view::<K>(b),
            pair,
            k,
            low,
            high,
        ),
        -(k * 0x1000_0000) <= low <= k * 0x1000_0000,
        -(k * 0x1000_0000) <= high <= k * 0x1000_0000,
    ensures
        ({
            let a0 = a[k as int].coeffs@[2 * pair as int] as int;
            let a1 = a[k as int].coeffs@[2 * pair as int + 1] as int;
            let b0 = b[k as int].coeffs@[2 * pair as int] as int;
            let b1 = b[k as int].coeffs@[2 * pair as int + 1] as int;
            let cached = cache.coeffs@[pair as int] as int;
            let next_low = low + a1 * cached + a0 * b0;
            let next_high = high + a0 * b1 + a1 * b0;
            &&& -0x800_0000 <= a1 * cached <= 0x800_0000
            &&& -0x800_0000 <= a0 * b0 <= 0x800_0000
            &&& -0x800_0000 <= a0 * b1 <= 0x800_0000
            &&& -0x800_0000 <= a1 * b0 <= 0x800_0000
            &&& -((k + 1) * 0x1000_0000) <= next_low <= (k + 1) * 0x1000_0000
            &&& -((k + 1) * 0x1000_0000) <= next_high <= (k + 1) * 0x1000_0000
            &&& basemul_sum(
                polyvec_ntt_view::<K>(a),
                polyvec_ntt_view::<K>(b),
                pair,
                k + 1,
                next_low,
                next_high,
            )
        }),
{
    reveal(polynomial_from_ntt_order);
    let av = polyvec_ntt_view::<K>(a);
    let bv = polyvec_ntt_view::<K>(b);
    let a0 = a[k as int].coeffs@[2 * pair as int] as int;
    let a1 = a[k as int].coeffs@[2 * pair as int + 1] as int;
    let b0 = b[k as int].coeffs@[2 * pair as int] as int;
    let b1 = b[k as int].coeffs@[2 * pair as int + 1] as int;
    let cached = cache.coeffs@[pair as int] as int;
    signed_product_bound(a1, cached, 4096, 32768);
    signed_product_bound(a0, b0, 4096, 32768);
    signed_product_bound(a0, b1, 4096, 32768);
    signed_product_bound(a1, b0, 4096, 32768);
    polyvec_view_valid::<K>(b);
    assert(cached == cache.coeffs@[mulcache_slot(false, pair) as int]);
    basemul_term_from(
        av.polynomials[k as int],
        bv.polynomials[k as int],
        pair,
        a0,
        a1,
        b0,
        b1,
        cached,
    );
    basemul_sum_step(
        av,
        bv,
        pair,
        k,
        low,
        high,
        a1 * cached + a0 * b0,
        a0 * b1 + a1 * b0,
    );
}

// =============================================================================
// Native versions
// =============================================================================

proof fn basemul_isum<const K: usize>(
    a: PolyVec<K>,
    b: PolyVec<K>,
    pair: nat,
    count: nat,
    low: spec_fn(nat) -> int,
    high: spec_fn(nat) -> int,
)
    requires
        b.valid(),
        pair < 128,
        count <= K,
        forall|k: nat| k < count ==> basemul_term(
            #[trigger] a.polynomials[k as int],
            b.polynomials[k as int],
            pair,
            low(k),
            high(k),
        ),
    ensures
        basemul_sum(a, b, pair, count, isum(count, low), isum(count, high)),
    decreases count,
{
    if count > 0 {
        let k = (count - 1) as nat;
        basemul_isum(a, b, pair, k, low, high);
        assert(basemul_term(
            a.polynomials[k as int],
            b.polynomials[k as int],
            pair,
            low(k),
            high(k),
        ));
        basemul_sum_step(
            a,
            b,
            pair,
            k,
            isum(k, low),
            isum(k, high),
            low(k),
            high(k),
        );
    }
}

proof fn accred_decodes(value: int, count: nat, product: spec_fn(nat) -> int)
    requires
        congruent(value, accred(count, product)),
    ensures
        zq(value) == montgomery_decode(isum(count, product)),
{
    let sum = isum(count, product);
    zq_congruent(value, 169 * sum);
    montgomery_decode_refines_zq(sum);
    zq_mul_refines(sum, 169);
    assert(169 * sum == sum * 169);
}

/// The two coefficients of the result, from those of the assembly.
proof fn basemul_native_pair<const K: usize>(
    a: PolyVec<K>,
    b: PolyVec<K>,
    pair: nat,
    low: spec_fn(nat) -> int,
    high: spec_fn(nat) -> int,
    z0: int,
    z1: int,
)
    requires
        a.valid(),
        b.valid(),
        pair < 128,
        forall|k: nat| k < K ==> basemul_term(
            #[trigger] a.polynomials[k as int],
            b.polynomials[k as int],
            pair,
            low(k),
            high(k),
        ),
        congruent(z0, accred(K as nat, low)),
        congruent(z1, accred(K as nat, high)),
    ensures
        ({
            let r = basemul_result(a, b).coefficients;
            &&& zq(z0) == r[(2 * pair) as int]
            &&& zq(z1) == r[(2 * pair + 1) as int]
        }),
{
    basemul_isum(a, b, pair, K as nat, low, high);
    accred_decodes(z0, K as nat, low);
    accred_decodes(z1, K as nat, high);
    basemul_output(a, b, pair, isum(K as nat, low), isum(K as nat, high));
}

#[cfg(mlk_arith_backend_aarch64)]
proof fn basemul_aarch64_pair<const K: usize>(
    a: Seq<Poly>,
    b: Seq<Poly>,
    cache: Seq<PolyMulcache>,
    z: Poly,
    pair: nat,
    x: spec_fn(nat, nat) -> int,
    y: spec_fn(nat, nat) -> int,
    yt: spec_fn(nat, nat) -> int,
)
    requires
        a.len() == K,
        b.len() == K,
        cache.len() == K,
        pair < 128,
        polyvec_bound(a, 0, 4096),
        forall|k: int| 0 <= k < K ==> mulcache_represents(
            false,
            #[trigger] cache[k].coeffs@,
            poly_ntt_view(b[k]),
        ),
        forall|k: nat, i: nat| #[trigger] x(k, i)
            == a[k as int].coeffs@[i as int] as int,
        forall|k: nat, i: nat| #[trigger] y(k, i)
            == b[k as int].coeffs@[i as int] as int,
        forall|k: nat, i: nat| #[trigger] yt(k, i)
            == cache[k as int].coeffs@[i as int] as int,
        backend::basemul_post(K as nat, x, y, yt, z.coeffs@),
    ensures
        same_pair(
            poly_ntt_view(z),
            basemul_result(
                polyvec_ntt_view::<K>(a),
                polyvec_ntt_view::<K>(b),
            ),
            pair,
        ),
{
    reveal(backend::basemul_post);
    reveal(polynomial_from_ntt_order);
    let av = polyvec_ntt_view::<K>(a);
    let bv = polyvec_ntt_view::<K>(b);
    let i = pair;
    let low = |k: nat| pmull(x(k, 2 * i), x(k, 2 * i + 1), y(k, 2 * i), yt(k, i));
    let high = |k: nat| pmull(
        x(k, 2 * i),
        x(k, 2 * i + 1),
        y(k, 2 * i + 1),
        y(k, 2 * i),
    );
    polyvec_view_valid::<K>(a);
    polyvec_view_valid::<K>(b);
    assert forall|k: nat| k < K implies basemul_term(
        #[trigger] av.polynomials[k as int],
        bv.polynomials[k as int],
        pair,
        low(k),
        high(k),
    ) by {
        assert(yt(k, i)
            == cache[k as int].coeffs@[mulcache_slot(false, pair) as int]);
        basemul_term_from(
            av.polynomials[k as int],
            bv.polynomials[k as int],
            pair,
            x(k, 2 * i),
            x(k, 2 * i + 1),
            y(k, 2 * i),
            y(k, 2 * i + 1),
            yt(k, i),
        );
    }
    let z0 = z.coeffs@[(2 * i) as int] as int;
    let z1 = z.coeffs@[(2 * i + 1) as int] as int;
    assert(congruent(z0, accred(K as nat, low)));
    assert(congruent(z1, accred(K as nat, high)));
    basemul_native_pair(av, bv, pair, low, high, z0, z1);
}

/// Where the AVX2 backend stores the `pair`-th pair of coefficients: in blocks
/// `j` of 16 low and 16 high coefficients, at index `i`.
#[cfg(mlk_arith_backend_x86_64_default)]
proof fn avx2_pair_slot(pair: nat, i: nat, j: nat)
    requires
        pair < 128,
        j == 4 * (pair / 64) + pair % 4,
        i == pair % 64 / 4,
    ensures
        i < 16,
        j < 8,
        j % 2 == pair % 2,
        avx_order(2 * pair) == 32 * j + i,
        avx_order(2 * pair + 1) == 32 * j + 16 + i,
        mulcache_slot(true, pair) == 16 * j + i,
{
}

#[cfg(mlk_arith_backend_x86_64_default)]
proof fn basemul_x86_64_pair<const K: usize>(
    a: Seq<Poly>,
    b: Seq<Poly>,
    cache: Seq<PolyMulcache>,
    z: Poly,
    pair: nat,
    x: spec_fn(nat, nat) -> int,
    c: spec_fn(nat, nat) -> int,
    dz: spec_fn(nat, nat) -> int,
)
    requires
        backend::custom_ntt_order(),
        a.len() == K,
        b.len() == K,
        cache.len() == K,
        pair < 128,
        polyvec_bound(a, 0, 4096),
        forall|k: int| 0 <= k < K ==> mulcache_represents(
            true,
            #[trigger] cache[k].coeffs@,
            poly_ntt_view(b[k]),
        ),
        forall|k: nat, i: nat| #[trigger] x(k, i)
            == a[k as int].coeffs@[i as int] as int,
        forall|k: nat, i: nat| #[trigger] c(k, i)
            == b[k as int].coeffs@[i as int] as int,
        forall|k: nat, i: nat| #[trigger] dz(k, i)
            == cache[k as int].coeffs@[i as int] as int,
        backend::basemul_post(K as nat, x, c, dz, z.coeffs@),
    ensures
        same_pair(
            poly_ntt_view(z),
            basemul_result(
                polyvec_ntt_view::<K>(a),
                polyvec_ntt_view::<K>(b),
            ),
            pair,
        ),
{
    reveal(backend::basemul_post);
    reveal(polynomial_from_ntt_order);
    let av = polyvec_ntt_view::<K>(a);
    let bv = polyvec_ntt_view::<K>(b);
    let j = 4 * (pair / 64) + pair % 4;
    let i = pair % 64 / 4;
    avx2_pair_slot(pair, i, j);
    let even = |k: nat| pmul0(
        x(k, 32 * j + i),
        x(k, 32 * j + 16 + i),
        c(k, 32 * j + i),
        dz(k, 16 * j + i),
    );
    let odd = |k: nat| pmul0_odd(
        x(k, 32 * j + i),
        x(k, 32 * j + 16 + i),
        c(k, 32 * j + i),
        dz(k, 16 * j + i),
    );
    let low = if j % 2 == 0 { even } else { odd };
    let high = |k: nat| pmul1(
        x(k, 32 * j + i),
        x(k, 32 * j + 16 + i),
        c(k, 32 * j + i),
        c(k, 32 * j + 16 + i),
    );
    polyvec_view_valid::<K>(a);
    polyvec_view_valid::<K>(b);
    assert forall|k: nat| k < K implies basemul_term(
        #[trigger] av.polynomials[k as int],
        bv.polynomials[k as int],
        pair,
        low(k),
        high(k),
    ) by {
        let a0 = x(k, 32 * j + i);
        let a1 = x(k, 32 * j + 16 + i);
        let b0 = c(k, 32 * j + i);
        let b1 = c(k, 32 * j + 16 + i);
        let d = dz(k, 16 * j + i);
        let cached = if pair % 2 == 0 { d } else { -d };
        let entry = cached_product(bv.polynomials[k as int], pair);
        assert(d == cache[k as int].coeffs@[mulcache_slot(true, pair) as int]);
        if pair % 2 == 1 {
            negated_twice(d, entry);
            assert(a1 * -d == -(a1 * d)) by (nonlinear_arith);
        }
        basemul_term_from(
            av.polynomials[k as int],
            bv.polynomials[k as int],
            pair,
            a0,
            a1,
            b0,
            b1,
            cached,
        );
    }
    let z0 = z.coeffs@[(32 * j + i) as int] as int;
    let z1 = z.coeffs@[(32 * j + 16 + i) as int] as int;
    assert(congruent(z0, accred(K as nat, low)));
    assert(congruent(z1, accred(K as nat, high)));
    basemul_native_pair(av, bv, pair, low, high, z0, z1);
}

#[cfg(mlk_arith_backend_x86_64_default)]
proof fn negated_twice(d: int, value: Zq)
    requires
        zq(d) == zq_sub(zq(0), value),
        value == zq(value.residue),
    ensures
        zq(-d) == value,
{
    zq_sub_refines(0, value.residue);
    zq_sub_refines(0, d);
    zq_sub_refines(0, -value.residue);
}

/// The postcondition of the native functions, for all K and backends.
pub(crate) proof fn basemul_native_refines<const K: usize>(
    a: Seq<Poly>,
    b: Seq<Poly>,
    cache: Seq<PolyMulcache>,
    z: Poly,
)
    requires
        backend::available(),
        a.len() == K,
        b.len() == K,
        cache.len() == K,
        polyvec_bound(a, 0, 4096),
        forall|k: int| 0 <= k < K ==> mulcache_represents(
            backend::custom_ntt_order(),
            #[trigger] cache[k].coeffs@,
            poly_ntt_view(b[k]),
        ),
        backend::basemul_post(
            K as nat,
            |k: nat, i: nat| a[k as int].coeffs@[i as int] as int,
            |k: nat, i: nat| b[k as int].coeffs@[i as int] as int,
            |k: nat, i: nat| cache[k as int].coeffs@[i as int] as int,
            z.coeffs@,
        ),
    ensures
        poly_ntt_view(z) == basemul_result(
            polyvec_ntt_view::<K>(a),
            polyvec_ntt_view::<K>(b),
        ),
{
    let x = |k: nat, i: nat| a[k as int].coeffs@[i as int] as int;
    let y = |k: nat, i: nat| b[k as int].coeffs@[i as int] as int;
    let yt = |k: nat, i: nat| cache[k as int].coeffs@[i as int] as int;
    poly_view_valid(z);
    polyvec_view_valid::<K>(a);
    polyvec_view_valid::<K>(b);
    assert forall|pair: nat| pair < 128 implies #[trigger] same_pair(
        poly_ntt_view(z),
        basemul_result(
            polyvec_ntt_view::<K>(a),
            polyvec_ntt_view::<K>(b),
        ),
        pair,
    ) by {
        #[cfg(mlk_arith_backend_aarch64)]
        basemul_aarch64_pair::<K>(a, b, cache, z, pair, x, y, yt);
        #[cfg(mlk_arith_backend_x86_64_default)]
        basemul_x86_64_pair::<K>(a, b, cache, z, pair, x, y, yt);
    }
    basemul_from_pairs(
        poly_ntt_view(z),
        polyvec_ntt_view::<K>(a),
        polyvec_ntt_view::<K>(b),
    );
}

} // verus!
