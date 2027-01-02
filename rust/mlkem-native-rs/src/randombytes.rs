// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Source of randomness for the randomized API; mirrors
//! `mlkem/src/randombytes.h`.

use core::ffi::c_int;

extern "C" {
    /// Fills `out[0..outlen]` with random bytes and returns 0, or returns
    /// another value on failure. Supplied by the application.
    #[link_name = "randombytes"]
    fn extern_randombytes(out: *mut u8, outlen: usize) -> c_int;
}

/// Fills `out` with random bytes from the application's `randombytes()`.
#[inline]
pub(crate) fn randombytes(out: &mut [u8]) -> Result<(), c_int> {
    // SAFETY: `out` is valid for writes of `out.len()` bytes.
    match unsafe { extern_randombytes(out.as_mut_ptr(), out.len()) } {
        0 => Ok(()),
        ret => Err(ret),
    }
}
