// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Checks of coefficient bounds; mirrors `mlkem/src/debug.h`. Active in
//! builds with debug assertions.

use crate::poly::Poly;
#[cfg(verus_only)]
use vstd::prelude::*;

/// Checks that all values are in `value_lb..value_ub`.
#[inline(always)]
#[track_caller]
#[verus_spec(
    requires
        forall|i: int| 0 <= i < values@.len() ==>
            value_lb <= #[trigger] values@[i] < value_ub,
)]
pub(crate) fn assert_bound(values: &[i16], value_lb: i32, value_ub: i32) {
    if cfg!(debug_assertions) {
        #[verus_spec(it =>
            invariant
                forall|i: int| 0 <= i < values@.len() ==>
                    value_lb <= #[trigger] values@[i] < value_ub,
        )]
        for &v in values {
            assert!(value_lb <= i32::from(v) && i32::from(v) < value_ub);
        }
    }
}

/// Checks that all values are smaller than `value_abs_bd` in absolute value.
#[inline(always)]
#[track_caller]
#[verus_spec(
    requires
        0 <= value_abs_bd,
        forall|i: int| 0 <= i < values@.len() ==>
            -value_abs_bd < #[trigger] values@[i] < value_abs_bd,
)]
pub(crate) fn assert_abs_bound(values: &[i16], value_abs_bd: i32) {
    assert_bound(values, -value_abs_bd + 1, value_abs_bd);
}

/// [`assert_bound`] for the coefficients of several polynomials.
#[inline(always)]
#[track_caller]
#[verus_spec(
    requires
        forall|k: int, i: int| 0 <= k < polys@.len() && 0 <= i < 256 ==>
            value_lb <= #[trigger] polys@[k].coeffs@[i] < value_ub,
)]
pub(crate) fn assert_bound_2d(polys: &[Poly], value_lb: i32, value_ub: i32) {
    if cfg!(debug_assertions) {
        #[verus_spec(it =>
            invariant
                forall|k: int, i: int| 0 <= k < polys@.len() && 0 <= i < 256 ==>
                    value_lb <= #[trigger] polys@[k].coeffs@[i] < value_ub,
        )]
        for poly in polys {
            assert_bound(&poly.coeffs, value_lb, value_ub);
        }
    }
}

/// [`assert_abs_bound`] for the coefficients of several polynomials.
#[inline(always)]
#[track_caller]
#[verus_spec(
    requires
        0 <= value_abs_bd,
        forall|k: int, i: int| 0 <= k < polys@.len() && 0 <= i < 256 ==>
            -value_abs_bd < #[trigger] polys@[k].coeffs@[i] < value_abs_bd,
)]
pub(crate) fn assert_abs_bound_2d(polys: &[Poly], value_abs_bd: i32) {
    assert_bound_2d(polys, -value_abs_bd + 1, value_abs_bd);
}
