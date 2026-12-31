// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Assumptions about the Keccak assembly for aarch64.
//
// The postconditions are those of the theorems in
// proofs/hol_light/aarch64/proofs, named in the comments. HOL Light proves them
// for the machine code, under the calling convention and for buffers that don't
// overlap. Verus takes on trust that
//
// - the theorems are transcribed correctly, here and in hol_light_keccak.rs,
// - the functions in fips202/native/aarch64/mod.rs pass these buffers and the
//   right constant tables, return `Success` if they ran the assembly, and
//   otherwise return `Fallback` and write nothing.
//
// The proofs don't need to know when a function succeeds. HOL Light has the
// states in one buffer, one after the other, as is the layout of
// `[[u64; 25]; 4]`.
//
// build.rs selects at most one implementation of each function. All have the
// same postcondition.

#[allow(unused_imports)]
use super::hol_light_keccak::keccak;
#[allow(unused_imports)]
use crate::native::NativeResult;
use vstd::prelude::*;

verus! {

/// Depending on the option, in the order below:
///
/// - `KECCAK_F1600_X1_SCALAR_SUBROUTINE_CORRECT` in
///   keccak_f1600_x1_scalar_aarch64_asm.ml
/// - `KECCAK_F1600_X1_V84A_SUBROUTINE_CORRECT` in
///   keccak_f1600_x1_v84a_aarch64_asm.ml
#[cfg(any(mlk_fips202_aarch64_need_x1_scalar, mlk_fips202_aarch64_need_x1_v84a))]
pub assume_specification[ crate::fips202::native::keccak_f1600_x1_native ](
    state: &mut [u64; 25],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success ==> final(state)@ == keccak(24, old(state)@),
        result == NativeResult::Fallback ==> final(state)@ == old(state)@,
;

/// Depending on the option, in the order below:
///
/// - `KECCAK_F1600_X4_V8A_SCALAR_HYBRID_SUBROUTINE_CORRECT` in
///   keccak_f1600_x4_v8a_scalar_hybrid_aarch64_asm.ml
/// - `KECCAK_F1600_X4_V8A_V84A_SCALAR_HYBRID_SUBROUTINE_CORRECT` in
///   keccak_f1600_x4_v8a_v84a_scalar_hybrid_aarch64_asm.ml
/// - `KECCAK_F1600_X2_V84A_SUBROUTINE_CORRECT` in
///   keccak_f1600_x2_v84a_aarch64_asm.ml, for the first and the last two states
#[cfg(any(
    mlk_fips202_aarch64_need_x4_v8a_scalar_hybrid,
    mlk_fips202_aarch64_need_x4_v8a_v84a_scalar_hybrid,
    mlk_fips202_aarch64_need_x2_v84a
))]
pub assume_specification[ crate::fips202::native::keccak_f1600_x4_native ](
    state: &mut [[u64; 25]; 4],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success ==> {
            &&& final(state)@[0]@ == keccak(24, old(state)@[0]@)
            &&& final(state)@[1]@ == keccak(24, old(state)@[1]@)
            &&& final(state)@[2]@ == keccak(24, old(state)@[2]@)
            &&& final(state)@[3]@ == keccak(24, old(state)@[3]@)
        },
        result == NativeResult::Fallback ==> final(state)@ == old(state)@,
;

} // verus!
