// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The polynomial that an array of coefficients represents, and the loops of
// poly_add and poly_sub.

use crate::lemmas::algebra::*;
use crate::specs::algebra::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn zq_seq(coefficients: Seq<i16>) -> Seq<Zq> {
    Seq::new(256, |i: int| zq(coefficients[i] as int))
}

pub(crate) open spec fn polynomial_from_i16(coefficients: Seq<i16>) -> Polynomial {
    Polynomial { coefficients: zq_seq(coefficients) }
}

pub(crate) open spec fn polynomial_add_fits_i16(
    lhs: Seq<i16>,
    rhs: Seq<i16>,
) -> bool {
    &&& lhs.len() == 256
    &&& rhs.len() == 256
    &&& forall|i: int| 0 <= i < 256 ==> {
        &&& -32768 <= lhs[i] as int + rhs[i] as int
        &&& lhs[i] as int + rhs[i] as int <= 32767
    }
}

pub(crate) open spec fn polynomial_sub_fits_i16(
    lhs: Seq<i16>,
    rhs: Seq<i16>,
) -> bool {
    &&& lhs.len() == 256
    &&& rhs.len() == 256
    &&& forall|i: int| 0 <= i < 256 ==> {
        &&& -32768 <= lhs[i] as int - rhs[i] as int
        &&& lhs[i] as int - rhs[i] as int <= 32767
    }
}

pub(crate) open spec fn polynomial_add_progress(
    current: Seq<i16>,
    lhs: Seq<i16>,
    rhs: Seq<i16>,
    count: usize,
) -> bool {
    &&& current.len() == 256
    &&& lhs.len() == 256
    &&& rhs.len() == 256
    &&& count <= 256
    &&& forall|i: int| 0 <= i < 256 ==> {
        if i < count {
            current[i] as int == lhs[i] as int + rhs[i] as int
        } else {
            current[i] == lhs[i]
        }
    }
}

pub(crate) open spec fn polynomial_sub_progress(
    current: Seq<i16>,
    lhs: Seq<i16>,
    rhs: Seq<i16>,
    count: usize,
) -> bool {
    &&& current.len() == 256
    &&& lhs.len() == 256
    &&& rhs.len() == 256
    &&& count <= 256
    &&& forall|i: int| 0 <= i < 256 ==> {
        if i < count {
            current[i] as int == lhs[i] as int - rhs[i] as int
        } else {
            current[i] == lhs[i]
        }
    }
}

pub(crate) proof fn polynomial_add_progress_refines(
    current: Seq<i16>,
    lhs: Seq<i16>,
    rhs: Seq<i16>,
)
    requires
        polynomial_add_progress(current, lhs, rhs, 256),
    ensures
        polynomial_from_i16(current)
            == polynomial_add(polynomial_from_i16(lhs), polynomial_from_i16(rhs)),
{
    let sum = polynomial_add(polynomial_from_i16(lhs), polynomial_from_i16(rhs));
    assert forall|i: int| 0 <= i < 256 implies
        #[trigger] zq_seq(current)[i] == sum.coefficients[i] by {
        zq_add_refines(lhs[i] as int, rhs[i] as int);
    }
    assert(zq_seq(current) =~= sum.coefficients);
}

pub(crate) proof fn polynomial_sub_progress_refines(
    current: Seq<i16>,
    lhs: Seq<i16>,
    rhs: Seq<i16>,
)
    requires
        polynomial_sub_progress(current, lhs, rhs, 256),
    ensures
        polynomial_from_i16(current)
            == polynomial_sub(polynomial_from_i16(lhs), polynomial_from_i16(rhs)),
{
    let difference = polynomial_sub(polynomial_from_i16(lhs), polynomial_from_i16(rhs));
    assert forall|i: int| 0 <= i < 256 implies
        #[trigger] zq_seq(current)[i] == difference.coefficients[i] by {
        zq_sub_refines(lhs[i] as int, rhs[i] as int);
    }
    assert(zq_seq(current) =~= difference.coefficients);
}

} // verus!
