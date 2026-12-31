// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

/// CPU features that the assembly may need, as `mlk_sys_cap` in C.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum SysCap {
    X86_64Avx2,
    X86_64Avx512,
    Aarch64Neon,
    Aarch64Sha3,
}

/// Whether the CPU has a feature. As in C, the answer is `true` unless the
/// program decides: assembly is built only if the build targets a CPU with
/// the feature.
#[cfg(not(mlkem_native_custom_capability))]
#[inline(always)]
pub fn sys_check_capability(_cap: SysCap) -> bool {
    true
}

/// Asks the program whether the CPU has a feature.
#[cfg(mlkem_native_custom_capability)]
#[inline(always)]
pub fn sys_check_capability(cap: SysCap) -> bool {
    extern "Rust" {
        fn mlkem_native_check_capability(cap: SysCap) -> bool;
    }
    // SAFETY: whoever sets the cfg defines the function with this signature.
    unsafe { mlkem_native_check_capability(cap) }
}
