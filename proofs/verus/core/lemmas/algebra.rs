// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Arithmetic in Z_q, and polynomials and vectors with reduced coefficients.

use crate::specs::algebra::*;
use vstd::prelude::*;

verus! {

pub(crate) proof fn zq_add_refines(lhs: int, rhs: int)
    ensures
        zq(lhs + rhs) == zq_add(zq(lhs), zq(rhs)),
{
    broadcast use vstd::arithmetic::div_mod::group_mod_properties;
}

pub(crate) proof fn zq_sub_refines(lhs: int, rhs: int)
    ensures
        zq(lhs - rhs) == zq_sub(zq(lhs), zq(rhs)),
{
    broadcast use vstd::arithmetic::div_mod::group_mod_properties;
}

pub(crate) proof fn zq_mul_refines(lhs: int, rhs: int)
    ensures
        zq(lhs * rhs) == zq_mul(zq(lhs), zq(rhs)),
{
    broadcast use vstd::arithmetic::div_mod::group_mod_properties;
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(
        lhs,
        rhs,
        mlkem_modulus(),
    );
}

pub(crate) proof fn zq_mul_commutes(lhs: Zq, rhs: Zq)
    ensures
        zq_mul(lhs, rhs) == zq_mul(rhs, lhs),
{
    assert(lhs.residue * rhs.residue == rhs.residue * lhs.residue)
        by (nonlinear_arith);
}

pub(crate) proof fn zq_add_commutes(lhs: Zq, rhs: Zq)
    ensures
        zq_add(lhs, rhs) == zq_add(rhs, lhs),
{
    assert(lhs.residue + rhs.residue == rhs.residue + lhs.residue);
}

pub(crate) proof fn zq_add_associates(lhs: Zq, middle: Zq, rhs: Zq)
    ensures
        zq_add(zq_add(lhs, middle), rhs)
            == zq_add(lhs, zq_add(middle, rhs)),
{
    broadcast use vstd::arithmetic::div_mod::group_mod_properties;
    assert(
        (lhs.residue + middle.residue) % 3329 + rhs.residue
            == rhs.residue + (lhs.residue + middle.residue) % 3329
    );
    vstd::arithmetic::div_mod::lemma_add_mod_noop_right(
        rhs.residue,
        lhs.residue + middle.residue,
        3329,
    );
    vstd::arithmetic::div_mod::lemma_add_mod_noop_right(
        lhs.residue,
        middle.residue + rhs.residue,
        3329,
    );
}

pub(crate) proof fn zq_mul_associates(lhs: Zq, middle: Zq, rhs: Zq)
    ensures
        zq_mul(zq_mul(lhs, middle), rhs)
            == zq_mul(lhs, zq_mul(middle, rhs)),
{
    broadcast use vstd::arithmetic::div_mod::group_mod_properties;
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
        lhs.residue * middle.residue,
        rhs.residue,
        3329,
    );
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(
        lhs.residue,
        middle.residue * rhs.residue,
        3329,
    );
    assert(
        (lhs.residue * middle.residue) * rhs.residue
            == lhs.residue * (middle.residue * rhs.residue)
    ) by (nonlinear_arith);
}

pub(crate) proof fn zq_mul_distributes_add(lhs: Zq, middle: Zq, rhs: Zq)
    ensures
        zq_mul(zq_add(lhs, middle), rhs)
            == zq_add(zq_mul(lhs, rhs), zq_mul(middle, rhs)),
{
    broadcast use vstd::arithmetic::div_mod::group_mod_properties;
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
        lhs.residue + middle.residue,
        rhs.residue,
        3329,
    );
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
        lhs.residue,
        rhs.residue,
        3329,
    );
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
        middle.residue,
        rhs.residue,
        3329,
    );
    vstd::arithmetic::div_mod::lemma_add_mod_noop(
        lhs.residue * rhs.residue,
        middle.residue * rhs.residue,
        3329,
    );
    assert(
        (lhs.residue + middle.residue) * rhs.residue
            == lhs.residue * rhs.residue + middle.residue * rhs.residue
    ) by (nonlinear_arith);
}

pub(crate) proof fn zq_mul_distributes_sub(lhs: Zq, middle: Zq, rhs: Zq)
    ensures
        zq_mul(zq_sub(lhs, middle), rhs)
            == zq_sub(zq_mul(lhs, rhs), zq_mul(middle, rhs)),
{
    broadcast use vstd::arithmetic::div_mod::group_mod_properties;
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
        lhs.residue - middle.residue,
        rhs.residue,
        3329,
    );
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
        lhs.residue,
        rhs.residue,
        3329,
    );
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
        middle.residue,
        rhs.residue,
        3329,
    );
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(
        lhs.residue * rhs.residue,
        middle.residue * rhs.residue,
        3329,
    );
    assert(
        (lhs.residue - middle.residue) * rhs.residue
            == lhs.residue * rhs.residue - middle.residue * rhs.residue
    ) by (nonlinear_arith);
}

// =============================================================================
// Powers
// =============================================================================

pub(crate) proof fn zq_mul_one(value: Zq)
    requires
        value == zq(value.residue),
    ensures
        zq_mul(value, zq(1)) == value,
{
    assert(1int % 3329 == 1);
    assert(value.residue * 1 == value.residue);
}

/// For proofs that hide the definitions
pub(crate) proof fn zq_pow_is_reduced(base: Zq, exponent: nat)
    ensures
        zq_pow(base, exponent) == zq(zq_pow(base, exponent).residue),
{
}

pub(crate) proof fn zq_pow_add(base: Zq, left: nat, right: nat)
    ensures
        zq_pow(base, left + right) == zq_mul(zq_pow(base, left), zq_pow(base, right)),
    decreases right,
{
    if right == 0 {
        zq_mul_one(zq_pow(base, left));
    } else {
        let r = (right - 1) as nat;
        zq_pow_add(base, left, r);
        zq_mul_associates(zq_pow(base, left), zq_pow(base, r), base);
        assert((left + right - 1) as nat == left + r);
    }
}

pub(crate) proof fn zq_pow_mul(base: Zq, exponent: nat, count: nat)
    ensures
        zq_pow(base, exponent * count) == zq_pow(zq_pow(base, exponent), count),
    decreases count,
{
    if count == 0 {
        assert(exponent * 0 == 0);
    } else {
        let c = (count - 1) as nat;
        zq_pow_mul(base, exponent, c);
        zq_pow_add(base, exponent * c, exponent);
        assert(exponent * count == exponent * c + exponent) by (nonlinear_arith)
            requires
                count == c + 1,
        ;
    }
}

/// ζ^256 = 1
pub(crate) proof fn root_pow_mod(exponent: nat)
    ensures
        zq_pow(mlkem_ntt_root(), exponent) == zq_pow(mlkem_ntt_root(), exponent % 256),
    decreases exponent,
{
    if exponent >= 256 {
        let e = (exponent - 256) as nat;
        root_pow_mod(e);
        zq_pow_add(mlkem_ntt_root(), e, 256);
        assert(zq_pow(mlkem_ntt_root(), 256) == zq(1)) by (compute);
        zq_mul_one(zq_pow(mlkem_ntt_root(), e));
        assert(e % 256 == exponent % 256);
    }
}

/// ζ^128 = -1
pub(crate) proof fn root_pow_half(exponent: nat)
    ensures
        zq_pow(mlkem_ntt_root(), exponent + 128) == zq_sub(
            zq(0),
            zq_pow(mlkem_ntt_root(), exponent),
        ),
{
    let x = zq_pow(mlkem_ntt_root(), exponent);
    zq_pow_add(mlkem_ntt_root(), exponent, 128);
    assert(zq_pow(mlkem_ntt_root(), 128) == zq(-1)) by (compute);
    zq_mul_refines(x.residue, -1);
    zq_sub_refines(0, x.residue);
}

/// Every coefficient carries the canonical representative of its residue.
pub(crate) open spec fn polynomial_reduced(value: Polynomial) -> bool {
    &&& value.valid()
    &&& forall|i: int| 0 <= i < 256 ==>
        value.coefficients[i] == zq(value.coefficients[i].residue)
}

} // verus!
