// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Compares the CPU detection of the crate with that of the standard library.

#![cfg(all(
    mlkem_native_runtime_cpu_detect,
    not(mlkem_native_custom_capability),
    target_arch = "x86_64"
))]

use mlkem_native_rs::capability::{sys_check_capability, SysCap};

#[test]
fn agrees_with_std() {
    let avx2 = is_x86_feature_detected!("avx2")
        && is_x86_feature_detected!("bmi2")
        && is_x86_feature_detected!("popcnt");
    let avx512 = avx2
        && is_x86_feature_detected!("avx512f")
        && is_x86_feature_detected!("avx512vl")
        && is_x86_feature_detected!("avx512dq");
    println!("AVX2: {avx2}, AVX-512: {avx512}");
    assert_eq!(sys_check_capability(SysCap::X86_64Avx2), avx2);
    assert_eq!(sys_check_capability(SysCap::X86_64Avx512), avx512);
}
