// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// WARNING: This file is auto-generated from scripts/autogen
//          in the mlkem-native repository.
//          Do not modify it directly.

//! The assembly functions of this backend and their constant tables.

use crate::native::asm::*;

asm_fn! {
    /// AArch64 scalar implementation of Keccak-f[1600] permutation for single state
    #[cfg(mlk_fips202_aarch64_need_x1_scalar)]
    extern "C"
    fn keccak_f1600_x1_scalar_aarch64_asm(
        state: *mut [u64; 25],
        rc: *const [u64; 24],
    );
}

asm_fn! {
    /// AArch64 ARMv8.4-A implementation of Keccak-f[1600] permutation for single state
    #[cfg(mlk_fips202_aarch64_need_x1_v84a)]
    #[arch_extension("sha3")]
    extern "C"
    fn keccak_f1600_x1_v84a_aarch64_asm(
        state: *mut [u64; 25],
        rc: *const [u64; 24],
    );
}

asm_fn! {
    /// AArch64 ARMv8.4-A implementation of Keccak-f[1600] permutation for two sequential states
    #[cfg(mlk_fips202_aarch64_need_x2_v84a)]
    #[arch_extension("sha3")]
    extern "C"
    fn keccak_f1600_x2_v84a_aarch64_asm(
        state: *mut [u64; 50],
        rc: *const [u64; 24],
    );
}

asm_fn! {
    /// AArch64 hybrid scalar/vector implementation of Keccak-f[1600] permutation for four sequential states
    #[cfg(mlk_fips202_aarch64_need_x4_v8a_scalar_hybrid)]
    extern "C"
    fn keccak_f1600_x4_v8a_scalar_hybrid_aarch64_asm(
        state: *mut [u64; 100],
        rc: *const [u64; 24],
    );
}

asm_fn! {
    /// AArch64 hybrid scalar/vector implementation of Keccak-f[1600] permutation for four sequential states with ARMv8.4-A optimizations
    #[cfg(mlk_fips202_aarch64_need_x4_v8a_v84a_scalar_hybrid)]
    #[arch_extension("sha3")]
    extern "C"
    fn keccak_f1600_x4_v8a_v84a_scalar_hybrid_aarch64_asm(
        state: *mut [u64; 100],
        rc: *const [u64; 24],
    );
}

/// `mlk_keccakf1600_round_constants` in `mlkem/src/fips202/native/aarch64/src/keccakf1600_round_constants.c`.
pub(crate) static KECCAKF1600_ROUND_CONSTANTS: Aligned<[u64; 24]> = Aligned([
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
]);
