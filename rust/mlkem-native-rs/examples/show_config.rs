// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Prints the configuration for rust/scripts/check-config, which compares it
//! with the C build of the same entry of test/configs/configs.yml.

use mlkem_native_rs::config;

// The code that a configuration supplies, such as its zeroization.
#[cfg(any(mlkem_native_custom_zeroize, mlkem_native_custom_capability))]
mod hooks {
    #[allow(unused_imports)]
    use mlkem_native_rs::capability::SysCap;
    include!(env!("RUST_TEST_HOOKS"));
}

/// The random source that the randomized API needs. This one always fails.
#[cfg(feature = "randomized")]
#[no_mangle]
extern "C" fn randombytes(_out: *mut u8, _outlen: usize) -> core::ffi::c_int {
    -1
}

fn main() {
    for level in config::PARAMETER_SETS {
        println!("level {level}");
    }
    for (name, set) in config::C_OPTIONS {
        println!("option {name} {}", *set as u8);
    }
}
