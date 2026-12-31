// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The mathematics that FIPS 203 uses: integers modulo q = 3329, polynomials
// modulo X^256 + 1, vectors of them, and BitRev7.

use vstd::prelude::*;

verus! {

pub open spec fn mlkem_modulus() -> int {
    3329
}

/// An integer modulo q, given by its residue in 0 .. q - 1
#[verifier::ext_equal]
pub ghost struct Zq {
    pub residue: int,
}

/// The integer `value` modulo q
pub open spec fn zq(value: int) -> Zq {
    Zq { residue: value % mlkem_modulus() }
}

pub open spec fn zq_add(a: Zq, b: Zq) -> Zq {
    zq(a.residue + b.residue)
}

pub open spec fn zq_sub(a: Zq, b: Zq) -> Zq {
    zq(a.residue - b.residue)
}

pub open spec fn zq_mul(a: Zq, b: Zq) -> Zq {
    zq(a.residue * b.residue)
}

pub open spec fn zq_pow(base: Zq, exponent: nat) -> Zq
    decreases exponent,
{
    if exponent == 0 {
        zq(1)
    } else {
        zq_mul(zq_pow(base, (exponent - 1) as nat), base)
    }
}

/// A polynomial, or its NTT representation: 256 integers modulo q
#[verifier::ext_equal]
pub ghost struct Polynomial {
    pub coefficients: Seq<Zq>,
}

impl Polynomial {
    pub open spec fn valid(self) -> bool {
        self.coefficients.len() == 256
    }
}

pub open spec fn polynomial_add(f: Polynomial, g: Polynomial) -> Polynomial {
    Polynomial {
        coefficients: Seq::new(256, |i: int| zq_add(f.coefficients[i], g.coefficients[i])),
    }
}

pub open spec fn polynomial_sub(f: Polynomial, g: Polynomial) -> Polynomial {
    Polynomial {
        coefficients: Seq::new(256, |i: int| zq_sub(f.coefficients[i], g.coefficients[i])),
    }
}

/// A vector of K polynomials
#[verifier::ext_equal]
pub ghost struct PolyVec<const K: usize> {
    pub polynomials: Seq<Polynomial>,
}

impl<const K: usize> PolyVec<K> {
    pub open spec fn valid(self) -> bool {
        &&& self.polynomials.len() == K
        &&& forall|i: int| 0 <= i < K ==> (#[trigger] self.polynomials[i]).valid()
    }
}

pub open spec fn add_vectors<const K: usize>(f: PolyVec<K>, g: PolyVec<K>) -> PolyVec<K> {
    PolyVec {
        polynomials: Seq::new(
            K as nat,
            |i: int| polynomial_add(f.polynomials[i], g.polynomials[i]),
        ),
    }
}

pub open spec fn pow2(exponent: nat) -> nat
    decreases exponent,
{
    if exponent == 0 {
        1
    } else {
        2 * pow2((exponent - 1) as nat)
    }
}

/// The lowest `width` bits of `value` in reverse order. BitRev7 of FIPS 203 is
/// the case width = 7.
pub open spec fn reverse_bits(value: nat, width: nat) -> nat
    decreases width,
{
    if width == 0 {
        0
    } else {
        value % 2 * pow2((width - 1) as nat) + reverse_bits(value / 2, (width - 1) as nat)
    }
}

/// ζ = 17, a primitive 256-th root of unity modulo q
pub open spec fn mlkem_ntt_root() -> Zq {
    zq(17)
}

} // verus!
