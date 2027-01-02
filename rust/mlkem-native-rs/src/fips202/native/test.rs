// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Checks that the native Keccak functions agree with the portable one, as
//! `test/src/test_unit.c` does for the C code.

use super::*;
use crate::capability::{sys_check_capability, SysCap};
use crate::fips202::keccakf1600::*;
use crate::native::NativeResult;

const NUM_RANDOM_TESTS: usize = 1000;

/// The Keccak functions which a configuration leaves to the portable code, or
/// for which the CPU lacks a feature, return `Fallback`, and leave the state as
/// it is.
#[test]
fn keccak() {
    let has = sys_check_capability;
    let sha3 = has(SysCap::Aarch64Neon) && has(SysCap::Aarch64Sha3);
    let x1 = cfg!(mlk_fips202_x86_64_need_x1_avx512) && has(SysCap::X86_64Avx512)
        || cfg!(mlk_fips202_aarch64_need_x1_v84a) && sha3
        || cfg!(mlk_fips202_aarch64_need_x1_scalar);
    let x4 = cfg!(mlk_fips202_x86_64_need_x4_avx512) && has(SysCap::X86_64Avx512)
        || cfg!(mlk_fips202_x86_64_need_x4_avx2) && has(SysCap::X86_64Avx2)
        || cfg!(mlk_fips202_aarch64_need_x4_v8a_scalar_hybrid) && has(SysCap::Aarch64Neon)
        || cfg!(any(
            mlk_fips202_aarch64_need_x4_v8a_v84a_scalar_hybrid,
            mlk_fips202_aarch64_need_x2_v84a
        )) && sha3;
    // Each output of the portable permutation is the next random state.
    let mut random = [0; KECCAK_LANES];
    let mut next = || {
        keccakf1600_permute_c(&mut random);
        random
    };
    for _ in 0..NUM_RANDOM_TESTS {
        let mut a = next();
        let mut b = a;
        assert_eq!(keccak_f1600_x1_native(&mut a) == NativeResult::Success, x1);
        if x1 {
            keccakf1600_permute_c(&mut b);
        }
        assert_eq!(a, b);

        let mut a: [_; KECCAK_WAY] = core::array::from_fn(|_| next());
        let mut b = a;
        assert_eq!(keccak_f1600_x4_native(&mut a) == NativeResult::Success, x4);
        if x4 {
            b.iter_mut().for_each(keccakf1600_permute_c);
        }
        assert_eq!(a, b);
    }
}
