// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! The C API of `mlkem-native-rs` as a static library. All functions are in
//! `mlkem-native-rs/src/capi.rs`; this crate adds the panic handler that a
//! `no_std` static library needs.

#![no_std]

pub use mlkem_native_rs::capi;

// The code that a test configuration supplies, such as its zeroization; see
// rust/scripts/build.
#[cfg(any(mlkem_native_custom_zeroize, mlkem_native_custom_capability))]
mod hooks {
    #[allow(unused_imports)]
    use mlkem_native_rs::capability::SysCap;
    include!(env!("RUST_TEST_HOOKS"));
}

extern "C" {
    fn abort() -> !;
}

/// Panics are bugs: no input to the C API causes one.
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo<'_>) -> ! {
    // SAFETY: `abort` is the function of the C standard library.
    unsafe { abort() }
}

/// The precompiled `core` of hosted targets refers to this symbol for
/// unwinding, which `panic = "abort"` rules out. Bare-metal targets do not
/// need it.
#[cfg(not(target_os = "none"))]
#[no_mangle]
extern "C" fn rust_eh_personality() {}
