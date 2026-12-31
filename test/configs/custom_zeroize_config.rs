// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// WARNING: This file is auto-generated from scripts/autogen
//          in the mlkem-native repository.
//          Do not modify it directly.

/// Overwrites `len` bytes at `ptr` with zeros.
///
/// # Safety
///
/// `ptr` must be valid for writes of `len` bytes.
#[no_mangle]
unsafe extern "Rust" fn mlkem_native_zeroize(ptr: *mut u8, len: usize) {
    for i in 0..len {
        // SAFETY: `i < len`, and the caller vouches for `len` bytes.
        unsafe { ptr.add(i).write_volatile(0) };
    }
}
