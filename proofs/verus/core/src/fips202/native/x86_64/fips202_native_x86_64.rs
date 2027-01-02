// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// WARNING: This file is auto-generated from scripts/autogen
//          in the mlkem-native repository.
//          Do not modify it directly.

//! The assembly functions of this backend and their constant tables.

use crate::native::asm::*;

asm_fn! {
    /// x86_64 AVX-512 Keccak-f[1600] permutation for a single state
    #[cfg(mlk_fips202_x86_64_need_x1_avx512)]
    extern "sysv64"
    fn keccak_f1600_x1_avx512_asm(
        state: *mut [u64; 25],
        rc: *const [u64; 24],
    );
}

asm_fn! {
    /// x86_64 AVX2 Keccak-f[1600] permutation for four sequential states
    #[cfg(mlk_fips202_x86_64_need_x4_avx2)]
    extern "sysv64"
    fn keccak_f1600_x4_avx2_asm(
        states: *mut [u64; 100],
        rc: *const [u64; 24],
        rho8: *const [u64; 4],
        rho56: *const [u64; 4],
    );
}

asm_fn! {
    /// x86_64 AVX-512 Keccak-f[1600] permutation for four sequential states
    #[cfg(mlk_fips202_x86_64_need_x4_avx512)]
    extern "sysv64"
    fn keccak_f1600_x4_avx512_asm(
        states: *mut [u64; 100],
        rc: *const [u64; 24],
    );
}

/// `mlk_keccakf1600_round_constants` in `mlkem/src/fips202/native/x86_64/src/keccakf1600_constants.c`.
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

/// `mlk_keccak_rho8` in `mlkem/src/fips202/native/x86_64/src/keccakf1600_constants.c`.
pub(crate) static KECCAK_RHO8: Aligned<[u64; 4]> = Aligned([
    0x0605040302010007,
    0x0e0d0c0b0a09080f,
    0x1615141312111017,
    0x1e1d1c1b1a19181f,
]);

/// `mlk_keccak_rho56` in `mlkem/src/fips202/native/x86_64/src/keccakf1600_constants.c`.
pub(crate) static KECCAK_RHO56: Aligned<[u64; 4]> = Aligned([
    0x0007060504030201,
    0x080f0e0d0c0b0a09,
    0x1017161514131211,
    0x181f1e1d1c1b1a19,
]);
