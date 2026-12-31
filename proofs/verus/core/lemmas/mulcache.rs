// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The cached products for the base multiplication. The AVX2 backend stores them
// in the order of its NTT, and without the minus sign of every other factor;
// its base multiplication makes up for the sign.

use crate::assumptions::{backend, hol_light::*};
use crate::lemmas::algebra::*;
use crate::lemmas::hol_light_ntt::*;
use crate::lemmas::montgomery::*;
use crate::lemmas::ntt::*;
use crate::lemmas::ntt_order::*;
use crate::lemmas::zetas::*;
use crate::specs::algebra::*;
use vstd::arithmetic::power::pow;
use vstd::compute::RangeAll;
use vstd::prelude::*;

verus! {

/// Where the product for the `pair`-th pair of coefficients is stored.
pub(crate) open spec fn mulcache_slot(custom_order: bool, pair: nat) -> nat {
    if custom_order {
        pair / 64 * 64 + 16 * (pair % 4) + (pair % 64) / 4
    } else {
        pair
    }
}

/// The constant γ of `BaseCaseMultiply` for the `pair`-th pair of coefficients
pub(crate) open spec fn pair_gamma(pair: nat) -> Zq {
    zq_pow(mlkem_ntt_root(), 2 * reverse_bits(pair, 7) + 1)
}

/// The product of the second coefficient of a pair and γ
pub(crate) open spec fn cached_product(p: Polynomial, pair: nat) -> Zq {
    zq_mul(p.coefficients[(2 * pair + 1) as int], pair_gamma(pair))
}

/// `values` is the mulcache of `input`.
pub(crate) open spec fn mulcache_represents(
    custom_order: bool,
    values: Seq<i16>,
    input: Polynomial,
) -> bool {
    forall|pair: nat| pair < 128 ==>
        zq(values[#[trigger] mulcache_slot(custom_order, pair) as int] as int)
            == if custom_order && pair % 2 == 1 {
            zq_sub(zq(0), cached_product(input, pair))
        } else {
            cached_product(input, pair)
        }
}

/// The factors in the AVX2 backend and in the portable code
spec fn mulcache_index_ok(pair: nat) -> bool {
    let k = mulcache_slot(true, pair);
    let r = k / 64;
    let q = k % 64;
    let t = 64 * r + 2 * (q / 32) + 4 * (q % 16);
    let negated = zq_sub(zq(0), pair_gamma(pair));
    let twiddle = ntt_twiddle(64 + pair / 2);
    &&& k < 128
    &&& avx_order(2 * pair + 1) == r * 128 + 32 * (q / 16) + q % 16 + 16
    &&& zq_pow(zq(17), 2 * bitreverse7(t) + 1) == if pair % 2 == 1 {
        negated
    } else {
        pair_gamma(pair)
    }
    &&& bitreverse7(pair) == reverse_bits(pair, 7)
    &&& pair_gamma(pair) == if pair % 2 == 1 { zq_sub(zq(0), twiddle) } else { twiddle }
}

proof fn mulcache_index(pair: nat)
    requires
        pair < 128,
    ensures
        mulcache_index_ok(pair),
{
    let ok = |i: int| mulcache_index_ok(i as nat);
    assert((0..128int).all_spec(|i: int| mulcache_index_ok(i as nat))) by (compute_only);
    vstd::compute::all_spec_ensures(0..128int, ok);
    assert(ok(pair as int));
}

/// `value` is congruent to `x * 17^e`, as in HOL Light.
proof fn mulcache_entry(value: i16, x: i16, e: nat)
    requires
        congruent(value as int, (x * pow(17, e)) % 3329),
    ensures
        zq(value as int) == zq_mul(zq(x as int), zq_pow(zq(17), e)),
{
    zq_congruent(value as int, x * pow(17, e));
    zq_mul_refines(x as int, pow(17, e));
    zq_of_pow(17, e);
}

proof fn negated_factor(x: int, m: Zq)
    ensures
        zq_mul(zq(x), zq_sub(zq(0), m)) == zq_sub(zq(0), zq_mul(zq(x), m)),
{
    zq_mul_commutes(zq(x), zq_sub(zq(0), m));
    zq_mul_distributes_sub(zq(0), m, zq(x));
    zq_mul_commutes(m, zq(x));
    zq_mul_refines(0, x);
    assert(0 * x == 0);
}

pub(crate) proof fn mulcache_refines(a: Seq<i16>, z: Seq<i16>)
    requires
        a.len() == 256,
        z.len() == 128,
        forall|i: nat| i < 128 ==>
            congruent(#[trigger] z[i as int] as int, mulcache(ival(a), i)),
    ensures
        mulcache_represents(false, z, polynomial_from_ntt_order(false, a)),
{
    reveal(polynomial_from_ntt_order);
    assert forall|pair: nat| pair < 128 implies
        zq(z[#[trigger] mulcache_slot(false, pair) as int] as int)
            == cached_product(polynomial_from_ntt_order(false, a), pair) by {
        mulcache_index(pair);
        assert(congruent(z[pair as int] as int, mulcache(ival(a), pair)));
        mulcache_entry(
            z[pair as int],
            a[(2 * pair + 1) as int],
            2 * bitreverse7(pair) + 1,
        );
    }
}

pub(crate) proof fn avx2_mulcache_refines(a: Seq<i16>, z: Seq<i16>)
    requires
        a.len() == 256,
        z.len() == 128,
        forall|i: nat| i < 128 ==>
            congruent(#[trigger] z[i as int] as int, avx2_mulcache(ival(a), i)),
    ensures
        mulcache_represents(true, z, polynomial_from_ntt_order(true, a)),
{
    reveal(polynomial_from_ntt_order);
    let p = polynomial_from_ntt_order(true, a);
    assert forall|pair: nat| pair < 128 implies
        zq(z[#[trigger] mulcache_slot(true, pair) as int] as int)
            == if pair % 2 == 1 {
            zq_sub(zq(0), cached_product(p, pair))
        } else {
            cached_product(p, pair)
        } by {
        let k = mulcache_slot(true, pair);
        let t = 64 * (k / 64) + 2 * (k % 64 / 32) + 4 * (k % 64 % 16);
        let x = a[avx_order(2 * pair + 1) as int];
        mulcache_index(pair);
        assert(congruent(z[k as int] as int, avx2_mulcache(ival(a), k)));
        mulcache_entry(z[k as int], x, 2 * bitreverse7(t) + 1);
        assert(p.coefficients[(2 * pair + 1) as int] == zq(x as int));
        negated_factor(x as int, pair_gamma(pair));
    }
}

pub(crate) proof fn mulcache_native_refines(a: Seq<i16>, z: Seq<i16>)
    requires
        a.len() == 256,
        z.len() == 128,
        backend::available(),
        backend::mulcache_post(a, z),
    ensures
        mulcache_represents(
            backend::custom_ntt_order(),
            z,
            polynomial_from_ntt_order(backend::custom_ntt_order(), a),
        ),
{
    #[cfg(mlk_arith_backend_x86_64_default)]
    avx2_mulcache_refines(a, z);
    #[cfg(mlk_arith_backend_aarch64)]
    mulcache_refines(a, z);
}

/// One iteration of `poly_mulcache_compute_c`.
pub(crate) proof fn mulcache_c_step(
    a: Seq<i16>,
    i: nat,
    zeta: i16,
    even: i16,
    odd: i16,
)
    requires
        a.len() == 256,
        i < 64,
        zeta == zetas()[(64 + i) as int],
        zq(even as int) == zq_mul(
            zq(a[(4 * i + 1) as int] as int),
            montgomery_decode(zeta as int),
        ),
        zq(odd as int) == zq_mul(
            zq(a[(4 * i + 3) as int] as int),
            montgomery_decode(-(zeta as int)),
        ),
    ensures
        ({
            let p = polynomial_from_ntt_order(false, a);
            &&& zq(even as int) == cached_product(p, 2 * i)
            &&& zq(odd as int) == cached_product(p, 2 * i + 1)
        }),
{
    reveal(polynomial_from_ntt_order);
    zetas_entry(64 + i);
    montgomery_decode_negates(zeta as int);
    mulcache_index(2 * i);
    mulcache_index(2 * i + 1);
}

} // verus!
