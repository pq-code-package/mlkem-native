// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Mirrors `mlkem/src/fips202/native/aarch64/`.

#[allow(dead_code)]
mod fips202_native_aarch64;

#[allow(unused_imports)]
pub(crate) use super::default::*;
#[allow(unused_imports)]
use {
    super::NativeResult,
    crate::capability::{sys_check_capability, SysCap},
    crate::fips202::keccakf1600::{KECCAK_LANES, KECCAK_WAY},
    crate::native::asm::{native_fn, AsmArg},
    fips202_native_aarch64::*,
};

native_fn! {
    #[cfg(mlk_fips202_aarch64_need_x1_scalar)]
    fn keccak_f1600_x1_native(state: &mut [u64; KECCAK_LANES]) =
        keccak_f1600_x1_scalar_aarch64_asm(state, &KECCAKF1600_ROUND_CONSTANTS.0);

    #[cfg(mlk_fips202_aarch64_need_x1_v84a)]
    [Aarch64Neon, Aarch64Sha3]
    fn keccak_f1600_x1_native(state: &mut [u64; KECCAK_LANES]) =
        keccak_f1600_x1_v84a_aarch64_asm(state, &KECCAKF1600_ROUND_CONSTANTS.0);

    #[cfg(mlk_fips202_aarch64_need_x4_v8a_scalar_hybrid)]
    [Aarch64Neon]
    fn keccak_f1600_x4_native(state: &mut [[u64; KECCAK_LANES]; KECCAK_WAY]) =
        keccak_f1600_x4_v8a_scalar_hybrid_aarch64_asm(
            state.as_mut_ptr().cast(), &KECCAKF1600_ROUND_CONSTANTS.0
        );

    #[cfg(mlk_fips202_aarch64_need_x4_v8a_v84a_scalar_hybrid)]
    [Aarch64Neon, Aarch64Sha3]
    fn keccak_f1600_x4_native(state: &mut [[u64; KECCAK_LANES]; KECCAK_WAY]) =
        keccak_f1600_x4_v8a_v84a_scalar_hybrid_aarch64_asm(
            state.as_mut_ptr().cast(), &KECCAKF1600_ROUND_CONSTANTS.0
        );

    #[cfg(mlk_fips202_aarch64_need_x2_v84a)]
    [Aarch64Neon, Aarch64Sha3]
    fn keccak_f1600_x4_native(state: &mut [[u64; KECCAK_LANES]; KECCAK_WAY]) =
        keccak_f1600_x2_v84a_aarch64_asm(state[..2].as_mut_ptr().cast(), &KECCAKF1600_ROUND_CONSTANTS.0);
        keccak_f1600_x2_v84a_aarch64_asm(state[2..].as_mut_ptr().cast(), &KECCAKF1600_ROUND_CONSTANTS.0);
}
