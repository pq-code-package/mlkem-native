// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The top-level correctness theorems: what the Rust code computes, in terms of
// the specifications in specs/.
//
// Each theorem is a function that only calls the code in question; Verus proves
// its postcondition. To understand a theorem, read the specifications it names,
// the definitions below, and assumptions/ for what is taken on trust.
//
// The AVX2 backend stores the result of the NTT in another order than FIPS 203.
// All theorems hold for all backends.

use crate::assumptions::{backend, hol_light::avx_order};
use crate::lemmas::ntt_order::polynomial_from_ntt_order;
use crate::lemmas::polynomial::*;
use crate::poly::{poly_invntt_tomont, poly_ntt, Poly};
use crate::specs::algebra::*;
use crate::specs::fips203::ntt::{NTT_inverse, NTT};
use vstd::prelude::*;

verus! {

// =============================================================================
// NTT
// =============================================================================

/// The index at which the code stores the coefficient that has index `i` in
/// FIPS 203, in NTT domain
pub(crate) open spec fn ntt_slot(custom_order: bool, i: int) -> int {
    if custom_order { avx_order(i as nat) as int } else { i }
}

/// `f` holds the coefficients of `p`, modulo q.
pub(crate) open spec fn represents(f: Poly, p: Polynomial) -> bool {
    &&& p.valid()
    &&& forall|i: int| 0 <= i < 256 ==>
        zq(f.coeffs@[i] as int) == #[trigger] p.coefficients[i]
}

/// `f` holds the coefficients of `p`, which is in NTT domain, modulo q. The
/// AVX2 backend stores them in another order than FIPS 203; see `ntt_slot`.
pub(crate) open spec fn represents_ntt(f: Poly, p: Polynomial) -> bool {
    &&& p.valid()
    &&& forall|i: int| 0 <= i < 256 ==>
        zq(f.coeffs@[ntt_slot(backend::custom_ntt_order(), i)] as int)
            == #[trigger] p.coefficients[i]
}

/// `f` holds the coefficients of `p`, multiplied by 2^16, modulo q.
pub(crate) open spec fn represents_montgomery(f: Poly, p: Polynomial) -> bool {
    &&& p.valid()
    &&& forall|i: int| 0 <= i < 256 ==>
        zq(f.coeffs@[i] as int)
            == zq_mul(#[trigger] p.coefficients[i], zq(65536))
}

/// All coefficients of `f` are smaller than `bound` in absolute value.
pub(crate) open spec fn bounded(f: Poly, bound: int) -> bool {
    forall|i: int| 0 <= i < 256 ==> -bound < #[trigger] f.coeffs@[i] < bound
}

/// `poly_ntt` computes FIPS 203, Algorithm 9.
fn ntt_correct(f: &mut Poly, Ghost(p): Ghost<Polynomial>)
    requires
        represents(*old(f), p),
        bounded(*old(f), 3329),
    ensures
        represents_ntt(*final(f), NTT(p)),
        bounded(*final(f), 8int * 3329),
{
    proof {
        assert(polynomial_from_i16(f.coeffs@).coefficients =~= p.coefficients);
    }
    poly_ntt(f);
    proof {
        reveal(polynomial_from_ntt_order);
        let result = polynomial_from_ntt_order(
            backend::custom_ntt_order(),
            f.coeffs@,
        );
        assert forall|i: int| 0 <= i < 256 implies
            zq(f.coeffs@[ntt_slot(backend::custom_ntt_order(), i)] as int)
                == #[trigger] NTT(p).coefficients[i] by {
            assert(result.coefficients[i] == NTT(p).coefficients[i]);
        }
    }
}

/// `poly_invntt_tomont` computes FIPS 203, Algorithm 10, and multiplies the
/// result by 2^16. This cancels the factor from the base multiplication.
fn inverse_ntt_correct(f: &mut Poly, Ghost(p): Ghost<Polynomial>)
    requires
        represents_ntt(*old(f), p),
    ensures
        represents_montgomery(*final(f), NTT_inverse(p)),
        bounded(*final(f), 8int * 3329),
{
    proof {
        reveal(polynomial_from_ntt_order);
        assert(polynomial_from_ntt_order(
            backend::custom_ntt_order(),
            f.coeffs@,
        ).coefficients =~= p.coefficients);
    }
    poly_invntt_tomont(f);
    proof {
        assert forall|i: int| 0 <= i < 256 implies
            zq(f.coeffs@[i] as int)
                == zq_mul(#[trigger] NTT_inverse(p).coefficients[i], zq(65536)) by {
            assert(polynomial_from_i16(f.coeffs@).coefficients[i]
                == zq(f.coeffs@[i] as int));
        }
    }
}

} // verus!
