// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Assumptions about the Keccak assembly for x86_64.
//
// The postconditions are those of the theorems in
// proofs/hol_light/x86_64/proofs, named in the comments. HOL Light proves them
// for the machine code, under the calling convention and for buffers that don't
// overlap. Verus takes on trust that
//
// - the theorems are transcribed correctly, here and in hol_light_keccak.rs,
// - the functions in fips202/native/x86_64/mod.rs pass these buffers and the
//   right constant tables, return `Success` if they ran the assembly, and
//   otherwise return `Fallback` and write nothing.
//
// The proofs don't need to know when a function succeeds. HOL Light has the
// four states in one buffer, one after the other, as is the layout of
// `[[u64; 25]; 4]`.

#[allow(unused_imports)]
use super::hol_light_keccak::keccak;
#[allow(unused_imports)]
use crate::native::NativeResult;
use vstd::prelude::*;

verus! {

/// `KECCAK_F1600_X1_AVX512_SUBROUTINE_CORRECT` in keccak_f1600_x1_avx512_asm.ml
#[cfg(mlk_fips202_x86_64_need_x1_avx512)]
pub assume_specification[ crate::fips202::native::keccak_f1600_x1_native ](
    state: &mut [u64; 25],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success ==> final(state)@ == keccak(24, old(state)@),
        result == NativeResult::Fallback ==> final(state)@ == old(state)@,
;

/// `KECCAK_F1600_X4_AVX512_SUBROUTINE_CORRECT` in keccak_f1600_x4_avx512_asm.ml
#[cfg(mlk_fips202_x86_64_need_x4_avx512)]
pub assume_specification[ crate::fips202::native::keccak_f1600_x4_avx512 ](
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

/// `KECCAK_F1600_X4_SUBROUTINE_CORRECT` in keccak_f1600_x4_avx2_asm.ml
#[cfg(mlk_fips202_x86_64_need_x4_avx2)]
pub assume_specification[ crate::fips202::native::keccak_f1600_x4_avx2 ](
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
