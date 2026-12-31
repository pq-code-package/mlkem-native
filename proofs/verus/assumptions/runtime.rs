// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Assumptions about Rust functions that Verus cannot read, because they
// contain inline assembly, volatile accesses or CPU detection, and about
// functions of the Rust standard library that vstd does not specify.

use crate::capability::SysCap;
use crate::verify::{Alloc, Zeroize};
use vstd::bytes::spec_u64_to_le_bytes;
use vstd::prelude::*;

verus! {

/// Whether the CPU has a capability. A function without further arguments:
/// the answer must not change while the program runs.
pub uninterp spec fn cpu_has(cap: SysCap) -> bool;

pub assume_specification[ crate::capability::sys_check_capability ](
    cap: SysCap,
) -> (result: bool)
    ensures
        result == cpu_has(cap),
;

// Value barriers return their argument.

pub assume_specification[ crate::verify::value_barrier_i32 ](
    b: i32,
) -> (result: i32)
    ensures
        result == b,
;

pub assume_specification[ crate::verify::value_barrier_u8 ](
    b: u8,
) -> (result: u8)
    ensures
        result == b,
;

// Local buffers and zeroization. Nothing is assumed about the content of a new
// buffer.

#[verifier::external_trait_specification]
pub(crate) trait ExZeroize {
    type ExternalTraitSpecificationFor: Zeroize;

    fn zeroize(&mut self);
}

pub assume_specification<T: Zeroize>[ Alloc::<T>::new ]() -> Alloc<T>
;

pub assume_specification<const N: usize>[ <[u8; N] as Zeroize>::zeroize ](
    s: &mut [u8; N],
)
    ensures
        forall|i: int| 0 <= i < N ==> #[trigger] final(s)@[i] == 0,
;

// Randomness comes from the application. It may fail, and nothing is assumed
// about the bytes.

#[cfg(feature = "randomized")]
pub assume_specification[ crate::randombytes::randombytes ](
    out: &mut [u8],
) -> (result: Result<(), core::ffi::c_int>)
    ensures
        final(out)@.len() == old(out)@.len(),
;

// Rust standard library

pub assume_specification<T, const N: usize>[ <[T]>::first_chunk::<N> ](
    s: &[T],
) -> (r: Option<&[T; N]>)
    ensures
        s@.len() >= N ==> (r matches Some(p) && p@ == s@.subrange(0, N as int)),
        s@.len() < N ==> r is None,
;

pub assume_specification<T, const N: usize>[ <[T]>::first_chunk_mut::<N> ](
    s: &mut [T],
) -> (r: Option<&mut [T; N]>)
    ensures
        old(s)@.len() >= N ==> (r matches Some(p)
            && p@ == old(s)@.subrange(0, N as int)
            && final(s)@ == final(p)@
                + old(s)@.subrange(N as int, old(s)@.len() as int)),
        old(s)@.len() < N ==> r is None && final(s)@ == old(s)@,
;

pub assume_specification[ u64::to_le_bytes ](x: u64) -> (r: [u8; 8])
    ensures
        r@ == spec_u64_to_le_bytes(x),
;

} // verus!
