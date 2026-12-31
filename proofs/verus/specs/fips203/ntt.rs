// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// FIPS 203, Section 4.3: the number-theoretic transform (NTT), and products of
// matrices and vectors in NTT domain (Section 2.4.7).
//
// The NTT and its inverse are defined by the sums that Algorithms 9 and 10
// compute, and not by the loops of these algorithms.

use crate::specs::algebra::*;
use vstd::prelude::*;

verus! {

// =============================================================================
// The NTT
// =============================================================================

/// The sum of f[2 * j + parity] * x^j for all j < `count`; `count` > 0
pub open spec fn ntt_sum(f: Seq<Zq>, parity: nat, count: nat, x: Zq) -> Zq
    decreases count,
{
    if count <= 1 {
        f[parity as int]
    } else {
        let j = (count - 1) as nat;
        zq_add(ntt_sum(f, parity, j, x), zq_mul(f[(2 * j + parity) as int], zq_pow(x, j)))
    }
}

/// Algorithm 9. By Equations 4.12 and 4.13, f̂[2i] + f̂[2i + 1] * X is
/// f mod X^2 - ζ^(2 * BitRev7(i) + 1). Hence, replace X^2 by this power of ζ.
pub open spec fn NTT(f: Polynomial) -> Polynomial {
    Polynomial {
        coefficients: Seq::new(256, |k: int| {
            let i = (k / 2) as nat;
            let parity = (k % 2) as nat;
            let x = zq_pow(mlkem_ntt_root(), 2 * reverse_bits(i, 7) + 1);
            ntt_sum(f.coefficients, parity, 128, x)
        }),
    }
}

/// ζ^-(2 * BitRev7(i) + 1), as ζ^256 = 1
pub open spec fn inverse_ntt_point(i: nat) -> Zq {
    zq_pow(mlkem_ntt_root(), (256nat - (2 * reverse_bits(i, 7) + 1)) as nat)
}

/// The sum of f̂[2 * i + parity] * ζ^-((2 * BitRev7(i) + 1) * j) for all
/// i < `count`
pub open spec fn inverse_ntt_sum(f_hat: Seq<Zq>, parity: nat, count: nat, j: nat) -> Zq
    decreases count,
{
    if count == 0 {
        zq(0)
    } else {
        let i = (count - 1) as nat;
        zq_add(
            inverse_ntt_sum(f_hat, parity, i, j),
            zq_mul(f_hat[(2 * i + parity) as int], zq_pow(inverse_ntt_point(i), j)),
        )
    }
}

/// Algorithm 10. The factor 3303 is 128^-1 modulo q.
pub open spec fn NTT_inverse(f_hat: Polynomial) -> Polynomial {
    Polynomial {
        coefficients: Seq::new(256, |k: int| {
            let j = (k / 2) as nat;
            let parity = (k % 2) as nat;
            zq_mul(inverse_ntt_sum(f_hat.coefficients, parity, 128, j), zq(3303))
        }),
    }
}

// =============================================================================
// Multiplication in NTT domain
// =============================================================================

/// Algorithm 12
pub open spec fn BaseCaseMultiply(a0: Zq, a1: Zq, b0: Zq, b1: Zq, gamma: Zq) -> (Zq, Zq) {
    let c0 = zq_add(zq_mul(a0, b0), zq_mul(zq_mul(a1, b1), gamma));  // Line 1
    let c1 = zq_add(zq_mul(a0, b1), zq_mul(a1, b0));  // Line 2
    (c0, c1)
}

/// Algorithm 11
pub open spec fn MultiplyNTTs(f: Polynomial, g: Polynomial) -> Polynomial {
    Polynomial {
        coefficients: Seq::new(256, |k: int| {
            let i = k / 2;
            let h = BaseCaseMultiply(  // Line 2
                f.coefficients[2 * i],
                f.coefficients[2 * i + 1],
                g.coefficients[2 * i],
                g.coefficients[2 * i + 1],
                zq_pow(mlkem_ntt_root(), 2 * reverse_bits(i as nat, 7) + 1),
            );
            if k % 2 == 0 { h.0 } else { h.1 }
        }),
    }
}

// =============================================================================
// Vectors and matrices
// =============================================================================

/// Algorithm 9 for each element of a vector (Section 2.4.8)
pub open spec fn ntt_vector<const K: usize>(f: PolyVec<K>) -> PolyVec<K> {
    PolyVec { polynomials: Seq::new(K as nat, |i: int| NTT(f.polynomials[i])) }
}

/// Algorithm 10 for each element of a vector (Section 2.4.8)
pub open spec fn inverse_ntt_vector<const K: usize>(f_hat: PolyVec<K>) -> PolyVec<K> {
    PolyVec { polynomials: Seq::new(K as nat, |i: int| NTT_inverse(f_hat.polynomials[i])) }
}

/// A K x K matrix of polynomials in NTT domain
#[verifier::ext_equal]
pub ghost struct NttMatrix<const K: usize> {
    pub rows: Seq<PolyVec<K>>,
}

impl<const K: usize> NttMatrix<K> {
    pub open spec fn valid(self) -> bool {
        &&& self.rows.len() == K
        &&& forall|i: int| 0 <= i < K ==> self.rows[i].valid()
    }
}

pub open spec fn transpose<const K: usize>(A: NttMatrix<K>) -> NttMatrix<K> {
    NttMatrix {
        rows: Seq::new(
            K as nat,
            |i: int| PolyVec {
                polynomials: Seq::new(K as nat, |j: int| A.rows[j].polynomials[i]),
            },
        ),
    }
}

/// The sum of u[j] * v[j] for all j < `count`
pub open spec fn multiply_ntts_vector_prefix<const K: usize>(
    u: PolyVec<K>,
    v: PolyVec<K>,
    count: nat,
) -> Polynomial
    decreases count,
{
    if count == 0 {
        Polynomial { coefficients: Seq::new(256, |i: int| zq(0)) }
    } else {
        let j = count - 1;
        polynomial_add(
            multiply_ntts_vector_prefix(u, v, j as nat),
            MultiplyNTTs(u.polynomials[j], v.polynomials[j]),
        )
    }
}

/// u^T ∘ v; Equation 2.14
pub open spec fn multiply_ntts_vector<const K: usize>(u: PolyVec<K>, v: PolyVec<K>) -> Polynomial {
    multiply_ntts_vector_prefix(u, v, K as nat)
}

/// A ∘ u; Equation 2.12
pub open spec fn matrix_vector_multiply<const K: usize>(
    A: NttMatrix<K>,
    u: PolyVec<K>,
) -> PolyVec<K> {
    PolyVec {
        polynomials: Seq::new(K as nat, |i: int| multiply_ntts_vector(A.rows[i], u)),
    }
}

} // verus!
