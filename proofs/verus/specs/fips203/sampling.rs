// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// FIPS 203, Section 4.2.2: sampling of polynomials.

use crate::specs::algebra::{zq, Polynomial};
use crate::specs::fips203::encoding::{polynomial_from_ints, BytesToBits};
use crate::specs::fips203::hash::XOF;
use vstd::prelude::*;

verus! {

// =============================================================================
// Algorithm 7: SampleNTT
// =============================================================================

/// Lines 6-15 of Algorithm 7. `a` is â[0 : j].
pub open spec fn sample_ntt_step(a: Seq<int>, C: Seq<u8>) -> Seq<int> {
    let d1 = C[0] + 256 * (C[1] as int % 16);  // Line 6
    let d2 = C[1] as int / 16 + 16 * C[2];  // Line 7
    let a = if d1 < 3329 { a.push(d1) } else { a };  // Lines 8-11
    if d2 < 3329 && a.len() < 256 { a.push(d2) } else { a }  // Lines 12-15
}

/// â[0 : j] after `n` iterations of the loop in Lines 4-16 of Algorithm 7, or
/// at its end if the loop ends earlier
pub open spec fn sample_ntt_loop(B: Seq<u8>, n: nat) -> Seq<int>
    decreases n,
{
    if n == 0 {
        seq![]
    } else {
        let a = sample_ntt_loop(B, (n - 1) as nat);
        if a.len() < 256 {
            let C = XOF(B, 3 * n).subrange(3 * n - 3, 3 * n as int);  // Line 5
            sample_ntt_step(a, C)
        } else {
            a
        }
    }
}

// The following functions are opaque to keep the proofs fast; this does not
// change their meaning.

/// Whether the loop in Algorithm 7 ends
#[verifier::opaque]
pub open spec fn SampleNTT_terminates(B: Seq<u8>) -> bool {
    exists|n: nat| #[trigger] sample_ntt_loop(B, n).len() == 256
}

/// Algorithm 7; only meaningful if the loop ends
#[verifier::opaque]
pub open spec fn SampleNTT(B: Seq<u8>) -> Polynomial {
    let n = choose|n: nat| #[trigger] sample_ntt_loop(B, n).len() == 256;
    polynomial_from_ints(sample_ntt_loop(B, n))
}

// =============================================================================
// Algorithm 8: SamplePolyCBD
// =============================================================================

/// The sum of b[start], ..., b[start + count - 1]
pub open spec fn bit_sum(b: Seq<int>, start: int, count: nat) -> int
    decreases count,
{
    if count == 0 {
        0
    } else {
        b[start] + bit_sum(b, start + 1, (count - 1) as nat)
    }
}

/// Algorithm 8
#[verifier::opaque]
pub open spec fn SamplePolyCBD_eta(B: Seq<u8>, eta: nat) -> Polynomial {
    let b = BytesToBits(B);  // Line 1
    Polynomial {
        coefficients: Seq::new(256, |i: int| {
            let x = bit_sum(b, 2 * i * eta, eta);  // Line 3
            let y = bit_sum(b, 2 * i * eta + eta, eta);  // Line 4
            zq(x - y)  // Line 5
        }),
    }
}

} // verus!
