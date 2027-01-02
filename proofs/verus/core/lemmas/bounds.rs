// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Bounds for coefficients and for products of them.

use vstd::prelude::*;

verus! {

/// Every coefficient in `[start, end)` is strictly between `-bound` and
/// `bound`.
pub(crate) open spec fn seq_abs_bound(
    coefficients: Seq<i16>,
    start: int,
    end: int,
    bound: int,
) -> bool {
    &&& 0 <= start
    &&& start <= end
    &&& end <= coefficients.len()
    &&& forall|i: int|
        start <= i && i < end ==> {
            &&& -bound < (coefficients[i] as int)
            &&& (coefficients[i] as int) < bound
        }
}

pub(crate) proof fn signed_product_bound(
    lhs: int,
    rhs: int,
    lhs_bound: int,
    rhs_bound: int,
)
    requires
        0 <= lhs_bound,
        0 <= rhs_bound,
        -lhs_bound <= lhs <= lhs_bound,
        -rhs_bound <= rhs <= rhs_bound,
    ensures
        -lhs_bound * rhs_bound <= lhs * rhs <= lhs_bound * rhs_bound,
{
    assert(0 <= lhs_bound * rhs_bound) by (nonlinear_arith)
        requires 0 <= lhs_bound, 0 <= rhs_bound;
    assert(-lhs_bound * rhs_bound == -(lhs_bound * rhs_bound))
        by (nonlinear_arith);
    if lhs < 0 {
        if rhs < 0 {
            assert(0 <= -lhs <= lhs_bound);
            assert(0 <= -rhs <= rhs_bound);
            assert(0 <= (-lhs) * (-rhs) <= lhs_bound * rhs_bound)
                by (nonlinear_arith)
                    requires
                        0 <= -lhs <= lhs_bound,
                        0 <= -rhs <= rhs_bound;
            assert(lhs * rhs == (-lhs) * (-rhs)) by (nonlinear_arith);
            assert(-lhs_bound * rhs_bound <= lhs * rhs <= lhs_bound * rhs_bound);
        } else {
            assert(0 <= -lhs <= lhs_bound);
            assert(0 <= rhs <= rhs_bound);
            assert(0 <= (-lhs) * rhs <= lhs_bound * rhs_bound)
                by (nonlinear_arith)
                    requires
                        0 <= -lhs <= lhs_bound,
                        0 <= rhs <= rhs_bound;
            assert(lhs * rhs == -((-lhs) * rhs)) by (nonlinear_arith);
            assert(-lhs_bound * rhs_bound <= lhs * rhs <= lhs_bound * rhs_bound);
        }
    } else if rhs < 0 {
        assert(0 <= lhs <= lhs_bound);
        assert(0 <= -rhs <= rhs_bound);
        assert(0 <= lhs * (-rhs) <= lhs_bound * rhs_bound)
            by (nonlinear_arith)
                requires
                    0 <= lhs <= lhs_bound,
                    0 <= -rhs <= rhs_bound;
        assert(lhs * rhs == -(lhs * (-rhs))) by (nonlinear_arith);
        assert(-lhs_bound * rhs_bound <= lhs * rhs <= lhs_bound * rhs_bound);
    } else {
        assert(0 <= lhs <= lhs_bound);
        assert(0 <= rhs <= rhs_bound);
        assert(0 <= lhs * rhs <= lhs_bound * rhs_bound)
            by (nonlinear_arith)
                requires
                    0 <= lhs <= lhs_bound,
                    0 <= rhs <= rhs_bound;
        assert(-lhs_bound * rhs_bound <= lhs * rhs <= lhs_bound * rhs_bound);
    }
}

/// For the sizes in params_k.rs, which are products with `MLKEM_K`
pub(crate) broadcast proof fn small_product_bound(a: int, b: int)
    requires
        0 <= a <= 4,
        0 <= b <= 1024,
    ensures
        0 <= #[trigger] (a * b) <= 4096,
{
    assert(0 <= a * b <= 4 * 1024) by (nonlinear_arith)
        requires
            0 <= a <= 4,
            0 <= b <= 1024,
    ;
}

} // verus!
