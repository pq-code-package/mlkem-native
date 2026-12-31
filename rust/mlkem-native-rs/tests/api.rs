// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! The tests of the bindings in `rust-bind/`, run on the Rust
//! implementation: both crates have the same API.

extern crate mlkem_native_rs as mlkem_native;

include!("../../../rust-bind/mlkem-native/tests/api.rs");

/// The consistency test of key generation needs random bytes, which the
/// application has to supply.
#[cfg(feature = "pct")]
#[no_mangle]
extern "C" fn randombytes(out: *mut u8, outlen: usize) -> core::ffi::c_int {
    // SAFETY: `out` is valid for writes of `outlen` bytes.
    unsafe { core::ptr::write_bytes(out, 0x5a, outlen) };
    0
}
