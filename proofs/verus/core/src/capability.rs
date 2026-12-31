// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Mirrors `mlkem/src/capability.h`.

#[cfg(verus_only)]
use vstd::prelude::*;

/// System capabilities that the native backends need; `mlk_sys_cap` in C.
/// Each target uses only some.
#[verus_verify]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum SysCap {
    /// AVX2, BMI2 and POPCNT
    X86_64Avx2,
    /// AVX-512F, AVX-512VL and AVX-512DQ
    X86_64Avx512,
    Aarch64Neon,
    Aarch64Sha3,
}

/// Whether the CPU has a capability.
///
/// As in C, a feature that is enabled at compile time is assumed to be there,
/// and build.rs leaves out the assembly that needs any other feature. So this
/// is always true and costs nothing. Also as in C, the target feature `avx2`
/// stands for BMI2 and POPCNT, too.
#[cfg(not(any(mlkem_native_custom_capability, mlkem_native_runtime_cpu_detect)))]
#[allow(dead_code)]
#[inline(always)]
pub fn sys_check_capability(_cap: SysCap) -> bool {
    true
}

/// Whether the CPU has a capability.
///
/// With `--cfg mlkem_native_runtime_cpu_detect`, the x86_64 assembly is always
/// built, and used if CPUID reports the features and the OS saves the
/// registers. There is no way to ask an AArch64 CPU that works on every OS and
/// without `std`, so the AArch64 backends depend on the target features alone.
#[cfg(all(mlkem_native_runtime_cpu_detect, not(mlkem_native_custom_capability)))]
#[allow(dead_code)]
#[inline]
pub fn sys_check_capability(cap: SysCap) -> bool {
    match cap {
        #[cfg(target_arch = "x86_64")]
        SysCap::X86_64Avx2 => x86_64::detect() & x86_64::AVX2 != 0,
        #[cfg(target_arch = "x86_64")]
        SysCap::X86_64Avx512 => x86_64::detect() & x86_64::AVX512 != 0,
        _ => true,
    }
}

#[cfg(all(
    mlkem_native_runtime_cpu_detect,
    not(mlkem_native_custom_capability),
    target_arch = "x86_64"
))]
mod x86_64 {
    use core::arch::x86_64::{__cpuid, __cpuid_count, _xgetbv};
    use core::sync::atomic::{AtomicU8, Ordering};

    const DETECTED: u8 = 1;
    pub(super) const AVX2: u8 = 2;
    pub(super) const AVX512: u8 = 4;

    /// The result of `query`, which is slow, or 0. Threads that race to set it
    /// all store the same value.
    static CAPS: AtomicU8 = AtomicU8::new(0);

    #[inline]
    pub(super) fn detect() -> u8 {
        match CAPS.load(Ordering::Relaxed) {
            0 => {
                let caps = query();
                CAPS.store(caps, Ordering::Relaxed);
                caps
            }
            caps => caps,
        }
    }

    #[allow(unused_unsafe)] // Newer versions of Rust make CPUID safe.
    fn query() -> u8 {
        let mut caps = DETECTED;
        // SAFETY: every x86_64 CPU has CPUID.
        let (max_leaf, leaf1) = unsafe { (__cpuid(0).eax, __cpuid(1)) };
        let osxsave = leaf1.ecx & (1 << 27) != 0;
        let popcnt = leaf1.ecx & (1 << 23) != 0;
        if max_leaf < 7 || !osxsave || !popcnt {
            return caps;
        }
        // SAFETY: OSXSAVE is set, so XGETBV is there.
        let xcr0 = unsafe { xcr0() };
        // SAFETY: as above.
        let leaf7 = unsafe { __cpuid_count(7, 0) };
        // The OS saves the XMM and YMM registers; the CPU has AVX2 and BMI2.
        let avx2 = (1 << 5) | (1 << 8);
        if xcr0 & 0x6 == 0x6 && leaf7.ebx & avx2 == avx2 {
            caps |= AVX2;
            // The OS saves the mask and ZMM registers; the CPU has AVX-512F,
            // AVX-512DQ and AVX-512VL.
            let avx512 = (1 << 16) | (1 << 17) | (1 << 31);
            if xcr0 & 0xe0 == 0xe0 && leaf7.ebx & avx512 == avx512 {
                caps |= AVX512;
            }
        }
        caps
    }

    #[target_feature(enable = "xsave")]
    unsafe fn xcr0() -> u64 {
        // SAFETY: the caller checked for XGETBV.
        unsafe { _xgetbv(0) }
    }
}

/// Asks the program whether the CPU has a feature.
#[cfg(mlkem_native_custom_capability)]
#[allow(dead_code)]
#[inline(always)]
pub fn sys_check_capability(cap: SysCap) -> bool {
    extern "Rust" {
        fn mlkem_native_check_capability(cap: SysCap) -> bool;
    }
    // SAFETY: whoever sets the cfg defines the function with this signature.
    unsafe { mlkem_native_check_capability(cap) }
}
