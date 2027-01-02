// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! The functions of the native Keccak API without native code: each returns
//! [`NativeResult::Fallback`]. A backend implements any subset of them and
//! takes the others from here.

use super::NativeResult;
use crate::fips202::keccakf1600::{KECCAK_LANES, KECCAK_WAY};
#[cfg(verus_only)]
use vstd::prelude::*;

/// Keccak-f\[1600\], in place.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_state)@ == old(_state)@,
)]
pub(crate) fn keccak_f1600_x1_native(_state: &mut [u64; KECCAK_LANES]) -> NativeResult {
    NativeResult::Fallback
}

/// Four-fold batched Keccak-f\[1600\], in place. The states are contiguous.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_state)@ == old(_state)@,
)]
pub(crate) fn keccak_f1600_x4_native(
    _state: &mut [[u64; KECCAK_LANES]; KECCAK_WAY],
) -> NativeResult {
    NativeResult::Fallback
}

/// XORs four equally long inputs into the states, from byte `offset` on.
///
/// The backend may keep the states in a custom format; if so, it must implement
/// all three x4 functions.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_state)@ == old(_state)@,
)]
pub(crate) fn keccakf1600_xor_bytes_x4_native(
    _state: &mut [[u64; KECCAK_LANES]; KECCAK_WAY],
    _data0: &[u8],
    _data1: &[u8],
    _data2: &[u8],
    _data3: &[u8],
    _offset: usize,
) -> NativeResult {
    NativeResult::Fallback
}

/// Copies four equally long outputs from the states, from byte `offset` on.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_state)@ == old(_state)@,
        final(_data0)@ == old(_data0)@,
        final(_data1)@ == old(_data1)@,
        final(_data2)@ == old(_data2)@,
        final(_data3)@ == old(_data3)@,
)]
pub(crate) fn keccakf1600_extract_bytes_x4_native(
    _state: &mut [[u64; KECCAK_LANES]; KECCAK_WAY],
    _data0: &mut [u8],
    _data1: &mut [u8],
    _data2: &mut [u8],
    _data3: &mut [u8],
    _offset: usize,
) -> NativeResult {
    NativeResult::Fallback
}
