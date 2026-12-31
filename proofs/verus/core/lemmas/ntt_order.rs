// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The order in which a polynomial in NTT domain is stored: that of FIPS 203,
// or the one of the AVX2 backend.

use crate::assumptions::hol_light::{avx_order, avx_unorder};
use crate::specs::algebra::*;
pub(crate) use crate::toplevel::ntt_slot;
use vstd::prelude::*;

verus! {

/// `avx_unorder` is the inverse of `avx_order`.
pub(crate) proof fn avx_orders(i: nat)
    requires
        i < 256,
    ensures
        avx_order(i) < 256,
        avx_unorder(i) < 256,
        avx_unorder(avx_order(i)) == i,
{
}

/// The polynomial in NTT domain that `values` represents.
#[verifier::opaque]
pub(crate) open spec fn polynomial_from_ntt_order(
    custom_order: bool,
    values: Seq<i16>,
) -> Polynomial {
    Polynomial {
        coefficients: Seq::new(
            256,
            |i: int| zq(values[ntt_slot(custom_order, i)] as int),
        ),
    }
}

} // verus!
