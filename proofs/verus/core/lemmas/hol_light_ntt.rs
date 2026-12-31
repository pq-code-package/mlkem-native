// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The NTT and inverse NTT as specified in HOL Light, for both backends, agree
// with those of FIPS 203.

use crate::assumptions::hol_light::*;
use crate::lemmas::algebra::*;
use crate::lemmas::montgomery::*;
use crate::lemmas::ntt::*;
use crate::lemmas::ntt_order::*;
use crate::lemmas::polynomial::*;
use crate::specs::algebra::*;
use crate::specs::fips203::ntt::*;
use vstd::arithmetic::power::pow;
use vstd::compute::RangeAll;
use vstd::prelude::*;

verus! {

// =============================================================================
// Sums
// =============================================================================

proof fn isum_ext(count: nat, f: spec_fn(nat) -> int, g: spec_fn(nat) -> int)
    requires
        forall|j: nat| j < count ==> #[trigger] f(j) == g(j),
    ensures
        isum(count, f) == isum(count, g),
    decreases count,
{
    if count > 0 {
        isum_ext((count - 1) as nat, f, g);
        assert(f((count - 1) as nat) == g((count - 1) as nat));
    }
}

/// Splits a sum into the even and the odd terms.
proof fn isum_pairs(count: nat, f: spec_fn(nat) -> int)
    ensures
        isum(2 * count, f)
            == isum(count, |a: nat| f(2 * a)) + isum(count, |a: nat| f(2 * a + 1)),
    decreases count,
{
    if count > 0 {
        isum_pairs((count - 1) as nat, f);
        reveal_with_fuel(isum, 3);
        assert((2 * count - 1) as nat == 2 * (count - 1) as nat + 1);
        assert((2 * count - 2) as nat == 2 * (count - 1) as nat);
    }
}

/// Splits a sum into the first and the last terms.
proof fn isum_split(first: nat, second: nat, f: spec_fn(nat) -> int)
    ensures
        isum(first + second, f)
            == isum(first, f) + isum(second, |i: nat| f(first + i)),
    decreases second,
{
    if second > 0 {
        isum_split(first, (second - 1) as nat, f);
        assert((first + second - 1) as nat == first + (second - 1) as nat);
    }
}

/// Bit reversal of the index does not change a sum.
proof fn isum_bitreverse(width: nat, base: nat, h: spec_fn(nat) -> int)
    ensures
        isum(pow2(width), |j: nat| h(base + reverse_bits(j, width)))
            == isum(pow2(width), |i: nat| h(base + i)),
    decreases width,
{
    let f = |j: nat| h(base + reverse_bits(j, width));
    let g = |i: nat| h(base + i);
    if width == 0 {
        assert(pow2(0) == 1);
        reveal_with_fuel(isum, 2);
        assert(f(0) == g(0));
    } else {
        let w = (width - 1) as nat;
        let half = pow2(w);
        assert(pow2(width) == 2 * half);
        isum_pairs(half, f);
        isum_split(half, half, g);
        isum_bitreverse(w, base, h);
        isum_bitreverse(w, base + half, h);
        let even = |a: nat| f(2 * a);
        let odd = |a: nat| f(2 * a + 1);
        let low = |j: nat| h(base + reverse_bits(j, w));
        let high = |j: nat| h(base + half + reverse_bits(j, w));
        assert forall|a: nat| a < half implies #[trigger] even(a) == low(a) by {
            assert((2 * a) / 2 == a && (2 * a) % 2 == 0);
            assert(0 * half == 0);
        }
        isum_ext(half, even, low);
        assert forall|a: nat| a < half implies #[trigger] odd(a) == high(a) by {
            assert((2 * a + 1) / 2 == a && (2 * a + 1) % 2 == 1);
            assert(1 * half == half);
        }
        isum_ext(half, odd, high);
        isum_ext(half, |i: nat| g(half + i), |i: nat| h(base + half + i));
    }
}

// =============================================================================
// Facts about finitely many indices, by computation
// =============================================================================

spec fn forward_index_ok(i: nat) -> bool {
    let k = avx_order(i);
    &&& k < 256
    &&& (k / 16) % 2 == i % 2
    &&& avx2_ntt_order(16 * (k / 32) + k % 16) == reverse_bits(i / 2, 7)
}

spec fn inverse_index_ok(j: nat) -> bool {
    let i = reverse_bits(j, 7);
    let s = avx2_ntt_order_prime(j);
    &&& i < 128
    &&& reverse_bits(i, 7) == j
    &&& s / 16 * 32 + s % 16 == avx_order(2 * i)
    &&& s / 16 * 32 + 16 + s % 16 == avx_order(2 * i + 1)
    &&& zq_pow(zq(1175), 2 * i + 1) == zq_pow(zq(17), (255 - 2 * i) as nat)
}

proof fn forward_index(i: nat)
    requires
        i < 256,
    ensures
        forward_index_ok(i),
{
    let ok = |i: int| forward_index_ok(i as nat);
    assert((0..256int).all_spec(|i: int| forward_index_ok(i as nat))) by (compute_only);
    vstd::compute::all_spec_ensures(0..256int, ok);
    assert(ok(i as int));
}

proof fn inverse_index(j: nat)
    requires
        j < 128,
    ensures
        inverse_index_ok(j),
{
    let ok = |j: int| inverse_index_ok(j as nat);
    assert((0..128int).all_spec(|j: int| inverse_index_ok(j as nat))) by (compute_only);
    vstd::compute::all_spec_ensures(0..128int, ok);
    assert(ok(j as int));
}

// =============================================================================
// Sums modulo q
// =============================================================================

pub(crate) proof fn zq_of_pow(base: int, exponent: nat)
    ensures
        zq(pow(base, exponent)) == zq_pow(zq(base), exponent),
    decreases exponent,
{
    reveal(pow);
    if exponent > 0 {
        zq_of_pow(base, (exponent - 1) as nat);
        zq_mul_refines(base, pow(base, (exponent - 1) as nat));
        zq_mul_commutes(zq(base), zq(pow(base, (exponent - 1) as nat)));
    }
}

pub(crate) proof fn zq_congruent(x: int, y: int)
    requires
        congruent(x, y % 3329),
    ensures
        zq(x) == zq(y),
{
    vstd::arithmetic::div_mod::lemma_mod_equivalence(x, y % 3329, 3329);
    vstd::arithmetic::div_mod::lemma_mod_twice(y, 3329);
}

/// The sum in `forward_ntt` and `avx2_forward_ntt` is that of Algorithm 9.
proof fn forward_sum(
    f: spec_fn(nat) -> int,
    p: Seq<Zq>,
    parity: nat,
    count: nat,
    exponent: nat,
)
    requires
        1 <= count <= 128,
        parity < 2,
        forall|i: nat| i < 256 ==> #[trigger] p[i as int] == zq(f(i)),
    ensures
        zq(isum(count, |j: nat| f(2 * j + parity) * pow(17, exponent * j)))
            == ntt_sum(p, parity, count, zq_pow(zq(17), exponent)),
    decreases count,
{
    let g = |j: nat| f(2 * j + parity) * pow(17, exponent * j);
    let j = (count - 1) as nat;
    let term = f(2 * j + parity);
    assert(p[(2 * j + parity) as int] == zq(term));
    assert(isum(count, g) == isum(j, g) + g(j));
    if count == 1 {
        assert(isum(0, g) == 0);
        assert(exponent * 0 == 0) by (nonlinear_arith);
        reveal(pow);
        assert(g(0) == f(parity));
    } else {
        forward_sum(f, p, parity, j, exponent);
        zq_of_pow(17, exponent * j);
        zq_pow_mul(zq(17), exponent, j);
        zq_mul_refines(term, pow(17, exponent * j));
        zq_add_refines(isum(j, g), g(j));
    }
}

/// The sum in `inverse_ntt` and `avx2_inverse_ntt`, after reordering its terms.
proof fn inverse_sum(
    f: spec_fn(nat) -> int,
    p: Seq<Zq>,
    parity: nat,
    count: nat,
    c: nat,
)
    requires
        count <= 128,
        parity < 2,
        forall|i: nat| i < 256 ==> #[trigger] p[i as int] == zq(f(i)),
    ensures
        zq(
            isum(
                count,
                |i: nat|
                    f(2 * i + parity)
                        * pow(1175, (2 * reverse_bits(i, 7) + 1) * c),
            ),
        ) == inverse_ntt_sum(p, parity, count, c),
    decreases count,
{
    let g = |i: nat|
        f(2 * i + parity) * pow(1175, (2 * reverse_bits(i, 7) + 1) * c);
    if count > 0 {
        let i = (count - 1) as nat;
        let r = reverse_bits(i, 7);
        let term = f(2 * i + parity);
        inverse_sum(f, p, parity, i, c);
        assert(p[(2 * i + parity) as int] == zq(term));
        zq_of_pow(1175, (2 * r + 1) * c);
        zq_pow_mul(zq(1175), 2 * r + 1, c);
        inverse_index(i);
        inverse_index(r);
        assert(zq_pow(zq(1175), 2 * r + 1) == inverse_ntt_point(i));
        zq_mul_refines(term, pow(1175, (2 * r + 1) * c));
        zq_add_refines(isum(i, g), g(i));
        assert(isum(count, g) == isum(i, g) + g(i));
    }
}

/// `inverse_ntt`, with the order of the input as a parameter.
proof fn inverse_transform(
    f: spec_fn(nat) -> int,
    g: spec_fn(nat) -> int,
    p: Polynomial,
    k: nat,
)
    requires
        k < 256,
        p.valid(),
        forall|i: nat| i < 256 ==> #[trigger] p.coefficients[i as int] == zq(f(i)),
        forall|j: nat| j < 128 ==> #[trigger] g(j)
            == f(2 * reverse_bits(j, 7) + k % 2)
                * pow(1175, (2 * j + 1) * (k / 2)),
    ensures
        zq(512 * isum(128, g)) == inverse_ntt_tomont(p).coefficients[k as int],
{
    let parity = k % 2;
    let c = k / 2;
    let h = |i: nat|
        f(2 * i + parity) * pow(1175, (2 * reverse_bits(i, 7) + 1) * c);
    let permuted = |j: nat| h(0 + reverse_bits(j, 7));
    assert forall|j: nat| j < 128 implies #[trigger] g(j) == permuted(j) by {
        inverse_index(j);
    }
    isum_ext(128, g, permuted);
    assert(pow2(7) == 128) by (compute_only);
    isum_bitreverse(7, 0, h);
    isum_ext(128, |i: nat| h(0 + i), h);
    inverse_sum(f, p.coefficients, parity, 128, c);
    zq_mul_refines(isum(128, h), 512);
    inverse_ntt_tomont_coefficient(p, k as int);
}

// =============================================================================
// Results
// =============================================================================

pub(crate) proof fn forward_ntt_refines(x: Seq<i16>, z: Seq<i16>)
    requires
        x.len() == 256,
        z.len() == 256,
        forall|i: nat| i < 256 ==>
            congruent(#[trigger] z[i as int] as int, forward_ntt(ival(x), i)),
    ensures
        polynomial_from_ntt_order(false, z) == NTT(polynomial_from_i16(x)),
{
    reveal(polynomial_from_ntt_order);
    let p = polynomial_from_i16(x);
    assert forall|k: int| 0 <= k < 256 implies
        #[trigger] polynomial_from_ntt_order(false, z).coefficients[k]
            == NTT(p).coefficients[k] by {
        let i = k as nat;
        forward_sum(
            ival(x), p.coefficients, i % 2, 128,
            2 * reverse_bits(i / 2, 7) + 1,
        );
        assert(congruent(z[i as int] as int, forward_ntt(ival(x), i)));
        assert((i / 2) % 128 == i / 2);
        zq_congruent(
            z[k] as int,
            isum(
                128,
                |j: nat|
                    ival(x)(2 * j + i % 2)
                        * pow(17, (2 * reverse_bits(i / 2, 7) + 1) * j),
            ),
        );
    }
    assert(polynomial_from_ntt_order(false, z).coefficients
        =~= NTT(p).coefficients);
}

pub(crate) proof fn avx2_forward_ntt_refines(x: Seq<i16>, z: Seq<i16>)
    requires
        x.len() == 256,
        z.len() == 256,
        forall|i: nat| i < 256 ==> congruent(
            #[trigger] z[i as int] as int,
            avx2_forward_ntt(ival(x), i),
        ),
    ensures
        polynomial_from_ntt_order(true, z) == NTT(polynomial_from_i16(x)),
{
    reveal(polynomial_from_ntt_order);
    let p = polynomial_from_i16(x);
    assert forall|k: int| 0 <= k < 256 implies
        #[trigger] polynomial_from_ntt_order(true, z).coefficients[k]
            == NTT(p).coefficients[k] by {
        let i = k as nat;
        let slot = avx_order(i);
        forward_index(i);
        forward_sum(
            ival(x), p.coefficients, i % 2, 128,
            2 * reverse_bits(i / 2, 7) + 1,
        );
        assert(congruent(z[slot as int] as int, avx2_forward_ntt(ival(x), slot)));
        zq_congruent(
            z[slot as int] as int,
            isum(
                128,
                |j: nat|
                    ival(x)(2 * j + i % 2)
                        * pow(17, (2 * reverse_bits(i / 2, 7) + 1) * j),
            ),
        );
    }
    assert(polynomial_from_ntt_order(true, z).coefficients
        =~= NTT(p).coefficients);
}

pub(crate) proof fn inverse_ntt_refines(x: Seq<i16>, z: Seq<i16>)
    requires
        x.len() == 256,
        z.len() == 256,
        forall|i: nat| i < 256 ==>
            congruent(#[trigger] z[i as int] as int, inverse_ntt(ival(x), i)),
    ensures
        polynomial_from_i16(z)
            == inverse_ntt_tomont(polynomial_from_ntt_order(false, x)),
{
    reveal(polynomial_from_ntt_order);
    let p = polynomial_from_ntt_order(false, x);
    assert forall|k: int| 0 <= k < 256 implies
        #[trigger] polynomial_from_i16(z).coefficients[k]
            == inverse_ntt_tomont(p).coefficients[k] by {
        let i = k as nat;
        let g = |j: nat|
            ival(x)(2 * bitreverse7(j) + i % 2)
                * pow(1175, (2 * j + 1) * (i / 2));
        inverse_transform(ival(x), g, p, i);
        assert(congruent(z[i as int] as int, inverse_ntt(ival(x), i)));
        zq_congruent(z[k] as int, 512 * isum(128, g));
    }
    assert(polynomial_from_i16(z).coefficients
        =~= inverse_ntt_tomont(p).coefficients);
}

pub(crate) proof fn avx2_inverse_ntt_refines(x: Seq<i16>, z: Seq<i16>)
    requires
        x.len() == 256,
        z.len() == 256,
        forall|i: nat| i < 256 ==> congruent(
            #[trigger] z[i as int] as int,
            avx2_inverse_ntt(ival(x), i),
        ),
    ensures
        polynomial_from_i16(z)
            == inverse_ntt_tomont(polynomial_from_ntt_order(true, x)),
{
    reveal(polynomial_from_ntt_order);
    let p = polynomial_from_ntt_order(true, x);
    assert forall|k: int| 0 <= k < 256 implies
        #[trigger] polynomial_from_i16(z).coefficients[k]
            == inverse_ntt_tomont(p).coefficients[k] by {
        let i = k as nat;
        let f = |s: nat| ival(x)(avx_order(s));
        let g = |j: nat|
            ival(x)(
                avx2_ntt_order_prime(j) / 16 * 32 + i % 2 * 16
                    + avx2_ntt_order_prime(j) % 16,
            ) * pow(1175, (2 * j + 1) * (i / 2));
        assert forall|j: nat| j < 128 implies #[trigger] g(j)
            == f(2 * reverse_bits(j, 7) + i % 2)
                * pow(1175, (2 * j + 1) * (i / 2)) by {
            inverse_index(j);
        }
        inverse_transform(f, g, p, i);
        assert(congruent(z[i as int] as int, avx2_inverse_ntt(ival(x), i)));
        zq_congruent(z[k] as int, 512 * isum(128, g));
    }
    assert(polynomial_from_i16(z).coefficients
        =~= inverse_ntt_tomont(p).coefficients);
}

} // verus!
