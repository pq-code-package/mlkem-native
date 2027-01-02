// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Mirrors `mlkem/src/fips202/native/x86_64/`.

#[allow(dead_code)]
mod fips202_native_x86_64;

#[allow(unused_imports)]
pub(crate) use super::default::*;
#[cfg(verus_only)]
use {crate::assumptions::hol_light_keccak::keccak, vstd::prelude::*};
#[allow(unused_imports)]
use {
    super::NativeResult,
    crate::capability::{sys_check_capability, SysCap},
    crate::fips202::keccakf1600::{KECCAK_LANES, KECCAK_WAY},
    crate::native::asm::{native_fn, AsmArg},
    fips202_native_x86_64::*,
};

/// As in C, this is the AVX-512 or the AVX2 implementation, depending on the
/// target features. Only detection at run time can choose between the two.
#[cfg(any(mlk_fips202_x86_64_need_x4_avx512, mlk_fips202_x86_64_need_x4_avx2))]
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Success ==> {
            &&& final(state)@[0]@ == keccak(24, old(state)@[0]@)
            &&& final(state)@[1]@ == keccak(24, old(state)@[1]@)
            &&& final(state)@[2]@ == keccak(24, old(state)@[2]@)
            &&& final(state)@[3]@ == keccak(24, old(state)@[3]@)
        },
        result == NativeResult::Fallback ==> final(state)@ == old(state)@,
)]
pub(crate) fn keccak_f1600_x4_native(
    state: &mut [[u64; KECCAK_LANES]; KECCAK_WAY],
) -> NativeResult {
    #[cfg(mlk_fips202_x86_64_need_x4_avx512)]
    if let NativeResult::Success = keccak_f1600_x4_avx512(state) {
        return NativeResult::Success;
    }
    #[cfg(mlk_fips202_x86_64_need_x4_avx2)]
    if let NativeResult::Success = keccak_f1600_x4_avx2(state) {
        return NativeResult::Success;
    }
    NativeResult::Fallback
}

native_fn! {
    #[cfg(mlk_fips202_x86_64_need_x1_avx512)]
    [X86_64Avx512]
    fn keccak_f1600_x1_native(state: &mut [u64; KECCAK_LANES]) =
        keccak_f1600_x1_avx512_asm(state, &KECCAKF1600_ROUND_CONSTANTS.0);

    #[cfg(mlk_fips202_x86_64_need_x4_avx512)]
    [X86_64Avx512]
    fn keccak_f1600_x4_avx512(state: &mut [[u64; KECCAK_LANES]; KECCAK_WAY]) =
        keccak_f1600_x4_avx512_asm(state.as_mut_ptr().cast(), &KECCAKF1600_ROUND_CONSTANTS.0);

    #[cfg(mlk_fips202_x86_64_need_x4_avx2)]
    [X86_64Avx2]
    fn keccak_f1600_x4_avx2(state: &mut [[u64; KECCAK_LANES]; KECCAK_WAY]) =
        keccak_f1600_x4_avx2_asm(
            state.as_mut_ptr().cast(),
            &KECCAKF1600_ROUND_CONSTANTS.0, &KECCAK_RHO8.0, &KECCAK_RHO56.0
        );
}
