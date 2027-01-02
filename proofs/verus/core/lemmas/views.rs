// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The mathematical values that polynomials, vectors and matrices in the code
// stand for.
//
// A `Poly` in NTT domain may be in a custom order, which depends on the backend;
// see ntt_order.rs. The type does not tell in which domain it is. Hence, there
// are two views: `*_view` for the normal domain, and for the NTT domain in the
// order of FIPS 203; and `*_ntt_view` for the NTT domain in the order of the
// backend.

use crate::assumptions::backend;
use crate::lemmas::ntt_order::*;
use crate::lemmas::polynomial::*;
use crate::poly::Poly;
use crate::specs::algebra::*;
use crate::specs::fips203::ntt::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn poly_view(p: Poly) -> Polynomial {
    polynomial_from_i16(p.coeffs@)
}

pub(crate) open spec fn poly_ntt_view(p: Poly) -> Polynomial {
    polynomial_from_ntt_order(backend::custom_ntt_order(), p.coeffs@)
}

pub(crate) open spec fn polyvec_view<const K: usize>(v: Seq<Poly>) -> PolyVec<K> {
    PolyVec { polynomials: Seq::new(K as nat, |k: int| poly_view(v[k])) }
}

pub(crate) open spec fn polyvec_ntt_view<const K: usize>(v: Seq<Poly>) -> PolyVec<K> {
    PolyVec { polynomials: Seq::new(K as nat, |k: int| poly_ntt_view(v[k])) }
}

/// All coefficients are in `lower..upper`.
pub(crate) open spec fn poly_bound(p: Poly, lower: int, upper: int) -> bool {
    forall|i: int| 0 <= i < 256 ==> lower <= #[trigger] p.coeffs@[i] < upper
}

/// All coefficients are smaller than `bound` in absolute value.
pub(crate) open spec fn poly_abs_bound(p: Poly, bound: int) -> bool {
    forall|i: int| 0 <= i < 256 ==> -bound < #[trigger] p.coeffs@[i] < bound
}

pub(crate) open spec fn polyvec_bound(v: Seq<Poly>, lower: int, upper: int) -> bool {
    forall|k: int, i: int| 0 <= k < v.len() && 0 <= i < 256 ==>
        lower <= #[trigger] v[k].coeffs@[i] < upper
}

pub(crate) open spec fn polyvec_abs_bound(v: Seq<Poly>, bound: int) -> bool {
    forall|k: int, i: int| 0 <= k < v.len() && 0 <= i < 256 ==>
        -bound < #[trigger] v[k].coeffs@[i] < bound
}

/// The coefficients of `sum` are exact sums, not only modulo q.
pub(crate) open spec fn poly_is_sum(sum: Poly, p: Poly, q: Poly) -> bool {
    forall|i: int| 0 <= i < 256 ==>
        #[trigger] sum.coeffs@[i] == p.coeffs@[i] + q.coeffs@[i]
}

pub(crate) proof fn poly_view_valid(p: Poly)
    ensures
        poly_view(p).valid(),
        poly_ntt_view(p).valid(),
{
    reveal(polynomial_from_ntt_order);
}

pub(crate) proof fn polyvec_view_valid<const K: usize>(v: Seq<Poly>)
    requires
        v.len() == K,
    ensures
        polyvec_view::<K>(v).valid(),
        polyvec_ntt_view::<K>(v).valid(),
{
    assert forall|k: int| 0 <= k < K implies poly_view(v[k]).valid()
        && poly_ntt_view(v[k]).valid() by {
        poly_view_valid(v[k]);
    }
}

} // verus!
