// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Constant-time comparisons and conditional operations, and zeroization;
//! mirrors `mlkem/src/verify.h`, which has the specification of every
//! function and explains the use of value barriers.

use core::ops::{Deref, DerefMut};

// The value barriers pass 32-bit values as `usize`.
const _: () = assert!(usize::BITS >= 32);
#[cfg(verus_only)]
use crate::assumptions::runtime::*;
#[cfg(verus_only)]
use vstd::prelude::*;

/// Value barrier through an empty inline assembly block that marks the value
/// as modified. Operates on a full register for all types.
#[cfg(all(
    not(mlkem_native_no_asm),
    any(
        target_arch = "x86",
        target_arch = "x86_64",
        target_arch = "arm",
        target_arch = "aarch64",
        target_arch = "riscv32",
        target_arch = "riscv64"
    )
))]
mod barrier {
    #[cfg(mlkem_native_no_asm_value_barrier)]
    #[inline(always)]
    pub(super) fn value_barrier(b: usize) -> usize {
        static CT_OPT_BLOCKER: usize = 0;
        // SAFETY: Reads an initialized static.
        b ^ unsafe { core::ptr::read_volatile(&raw const CT_OPT_BLOCKER) }
    }

    #[cfg(not(mlkem_native_no_asm_value_barrier))]
    #[inline(always)]
    pub(super) fn value_barrier(mut b: usize) -> usize {
        // SAFETY: The assembly is empty.
        unsafe {
            core::arch::asm!("/* {0} */", inout(reg) b, options(nomem, nostack, preserves_flags));
        }
        b
    }

    #[cfg(not(mlkem_native_custom_zeroize))]
    #[inline(always)]
    pub(super) fn zeroize<T: Copy, const N: usize>(x: &mut [T; N], zero: T) {
        *x = [zero; N];
        /* This follows OpenSSL and seems sufficient to prevent the compiler
         * from optimizing away the memset. */
        // SAFETY: The assembly is empty. Without `nomem`, the compiler has to
        // assume that it reads the memory at the pointer.
        unsafe {
            core::arch::asm!("/* {0} */", in(reg) x.as_mut_ptr(), options(nostack, preserves_flags));
        }
    }
}

/// Value barrier through a volatile read of a global that is 0, and
/// zeroization through volatile writes, for targets without stable inline
/// assembly and for `--cfg mlkem_native_no_asm`.
#[cfg(not(all(
    not(mlkem_native_no_asm),
    any(
        target_arch = "x86",
        target_arch = "x86_64",
        target_arch = "arm",
        target_arch = "aarch64",
        target_arch = "riscv32",
        target_arch = "riscv64"
    )
)))]
mod barrier {
    static CT_OPT_BLOCKER: usize = 0;

    #[inline(always)]
    pub(super) fn value_barrier(b: usize) -> usize {
        // SAFETY: Reads an initialized static.
        b ^ unsafe { core::ptr::read_volatile(&raw const CT_OPT_BLOCKER) }
    }

    #[cfg(not(mlkem_native_custom_zeroize))]
    #[inline(always)]
    pub(super) fn zeroize<T: Copy, const N: usize>(x: &mut [T; N], zero: T) {
        for v in x {
            // SAFETY: `v` is a reference.
            unsafe { core::ptr::write_volatile(v, zero) };
        }
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    }
}

#[inline(always)]
pub(crate) fn value_barrier_i32(b: i32) -> i32 {
    barrier::value_barrier(b as usize) as i32
}

#[inline(always)]
pub(crate) fn value_barrier_u8(b: u8) -> u8 {
    barrier::value_barrier(usize::from(b)) as u8
}

/// Return 0 if input is non-negative, and -1 otherwise.
#[inline]
#[verus_spec(result =>
    ensures
        result == if x < 0 { 0xffffu16 } else { 0u16 },
)]
pub(crate) fn ct_cmask_neg_i16(x: i16) -> u16 {
    let mut tmp = value_barrier_i32(i32::from(x));
    proof! {
        assert(tmp as i16 == tmp ==> (tmp >> 16) as u16 == (if tmp < 0 { 0xffffu16 } else { 0u16 }))
            by (bit_vector);
    }
    tmp >>= 16;
    tmp as u16
}

/// Return 0 if input is zero, and -1 otherwise.
#[inline]
#[verus_spec(result =>
    ensures
        result == if x == 0 { 0u16 } else { 0xffffu16 },
)]
pub(crate) fn ct_cmask_nonzero_u16(x: u16) -> u16 {
    let mut tmp = value_barrier_i32(-i32::from(x));
    proof! {
        assert(-65535 <= tmp <= 0 ==> (tmp >> 16) as u16 == (if tmp == 0 { 0u16 } else { 0xffffu16 }))
            by (bit_vector);
    }
    tmp >>= 16;
    tmp as u16
}

/// Return 0 if input is zero, and -1 otherwise.
#[inline]
#[verus_spec(result =>
    ensures
        result == if x == 0 { 0u8 } else { 0xffu8 },
)]
pub(crate) fn ct_cmask_nonzero_u8(x: u8) -> u8 {
    let mask = ct_cmask_nonzero_u16(u16::from(x));
    proof! {
        assert((0u16 & 0xFF) as u8 == 0u8 && (0xffffu16 & 0xFF) as u8 == 0xffu8)
            by (bit_vector);
    }
    (mask & 0xFF) as u8
}

/// Functionally equivalent to cond != 0 ? a : b, but implemented with guards
/// against compiler-introduced branches.
#[inline]
#[verus_spec(result =>
    ensures
        result == if cond != 0 { a } else { b },
)]
pub(crate) fn ct_sel_int16(a: i16, b: i16, cond: u16) -> i16 {
    let au = a as u16;
    let bu = b as u16;
    proof! {
        assert((bu ^ (0xffffu16 & (au ^ bu))) == au && (bu ^ (0u16 & (au ^ bu))) == bu)
            by (bit_vector);
        assert(a as u16 as i16 == a && b as u16 as i16 == b) by (bit_vector);
    }
    let res = bu ^ (ct_cmask_nonzero_u16(cond) & (au ^ bu));
    res as i16
}

/// Functionally equivalent to cond != 0 ? a : b, but implemented with guards
/// against compiler-introduced branches.
#[inline]
#[verus_spec(result =>
    ensures
        result == if cond != 0 { a } else { b },
)]
pub(crate) fn ct_sel_uint8(a: u8, b: u8, cond: u8) -> u8 {
    proof! {
        assert((b ^ (0xffu8 & (a ^ b))) == a && (b ^ (0u8 & (a ^ b))) == b)
            by (bit_vector);
    }
    b ^ (ct_cmask_nonzero_u8(cond) & (a ^ b))
}

/// Compare two arrays for equality in constant time. Returns 0 if they are
/// equal, and 0xFF otherwise.
#[inline]
#[verus_spec(result =>
    ensures
        result == if a@ == b@ { 0u8 } else { 0xffu8 },
)]
pub(crate) fn ct_memcmp<const LEN: usize>(a: &[u8; LEN], b: &[u8; LEN]) -> u8 {
    let mut r: u8 = 0;
    let mut s: u8 = 0;

    #[verus_spec(
        invariant
            r == 0 <==> forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
    )]
    for i in 0..LEN {
        proof! {
            let (x, y) = (a@[i as int], b@[i as int]);
            assert((r | (x ^ y)) == 0 <==> r == 0 && x == y) by (bit_vector);
        }
        r |= a[i] ^ b[i];
        /* s is useless, but prevents the loop from being aborted once r=0xff. */
        s ^= a[i] ^ b[i];
    }

    /*
     * - Convert r into a mask; this may not be necessary, but is an additional
     *   safeguard towards leaking information about a and b.
     * - XOR twice with s, separated by a value barrier, to prevent the compiler
     *   from dropping the s computation in the loop.
     */
    proof! {
        assert((0u8 ^ s) ^ s == 0u8 && (0xffu8 ^ s) ^ s == 0xffu8) by (bit_vector);
        assert(r == 0 ==> a@ =~= b@);
    }
    value_barrier_u8(ct_cmask_nonzero_u8(r) ^ s) ^ s
}

/// Copy x to r if b is zero; don't modify r if b is non-zero. Runs in
/// constant time.
#[inline]
#[verus_spec(
    ensures
        final(r)@ == if b == 0 { x@ } else { old(r)@ },
)]
pub(crate) fn ct_cmov_zero<const LEN: usize>(r: &mut [u8; LEN], x: &[u8; LEN], b: u8) {
    #[verus_spec(
        invariant
            forall|j: int| 0 <= j < LEN ==>
                #[trigger] r@[j] == if j < i && b == 0 { x@[j] } else { old(r)@[j] },
    )]
    for i in 0..LEN {
        r[i] = ct_sel_uint8(r[i], x[i], b);
    }
    proof! {
        assert(r@ =~= if b == 0 { x@ } else { old(r)@ });
    }
}

/// Force-zeroize a buffer.
pub(crate) trait Zeroize {
    const ZERO: Self;
    fn zeroize(&mut self);
}

macro_rules! impl_zeroize {
    ($($int:ty),*) => {$(
        impl<const N: usize> Zeroize for [$int; N] {
            const ZERO: Self = [0; N];

            #[cfg(mlkem_native_custom_zeroize)]
            #[inline(always)]
            fn zeroize(&mut self) {
                extern "Rust" {
                    fn mlkem_native_zeroize(ptr: *mut u8, len: usize);
                }
                // SAFETY: `self` is valid for writes of its size, and whoever
                // sets the cfg defines the function with this signature.
                unsafe { mlkem_native_zeroize(self.as_mut_ptr().cast(), size_of_val(self)) };
            }

            #[cfg(not(mlkem_native_custom_zeroize))]
            #[inline(always)]
            fn zeroize(&mut self) {
                barrier::zeroize(self, 0);
            }
        }
    )*};
}
impl_zeroize!(u8, i16, u64);

impl<T: Zeroize, const N: usize> Zeroize for [T; N] {
    const ZERO: Self = [T::ZERO; N];

    #[inline(always)]
    fn zeroize(&mut self) {
        for x in self {
            x.zeroize();
        }
    }
}

/// An aligned local buffer that is zeroized when it goes out of scope, on
/// every path. Replaces `MLK_ALIGN`, `MLK_ALLOC`, `MLK_FREE` and explicit
/// calls to `mlk_zeroize` in the C code.
#[verus_verify]
#[repr(C, align(32))]
pub(crate) struct Alloc<T: Zeroize>(T);

#[cfg(verus_only)]
verus! {

impl<T: Zeroize> View for Alloc<T> {
    type V = T;

    closed spec fn view(&self) -> T {
        self.0
    }
}

} // verus!

impl<T: Zeroize> Alloc<T> {
    #[inline(always)]
    pub(crate) fn new() -> Self {
        Self(T::ZERO)
    }
}

#[verus_verify]
impl<T: Zeroize> Deref for Alloc<T> {
    type Target = T;

    #[inline(always)]
    #[verus_spec(r =>
        ensures
            *r == self@,
    )]
    fn deref(&self) -> &T {
        &self.0
    }
}

#[verus_verify]
impl<T: Zeroize> DerefMut for Alloc<T> {
    #[inline(always)]
    #[verus_spec(r =>
        ensures
            *r == old(self)@,
            final(self)@ == *final(r),
    )]
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

impl<T: Zeroize> Drop for Alloc<T> {
    #[inline(always)]
    fn drop(&mut self) {
        /* Specification: Partially implements
         * @[FIPS203, Section 3.3, Destruction of intermediate values] */
        self.0.zeroize();
    }
}
