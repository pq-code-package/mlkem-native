// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! The functions of the native arithmetic API without native code: each
//! returns [`NativeResult::Fallback`]. A backend implements any subset of them
//! and takes the others from here.

use super::NativeResult;
use crate::params::*;
use crate::poly::{Poly, PolyMulcache};
#[cfg(verus_only)]
use vstd::prelude::*;

/// Whether the native NTT uses a custom order of the coefficients;
/// `MLK_USE_NATIVE_NTT_CUSTOM_ORDER` in C. If so, the native NTT, inverse
/// NTT, mulcache, base multiplication, and conversions to and from bytes
/// must succeed or fall back together.
#[verus_verify]
pub(crate) const USE_NATIVE_NTT_CUSTOM_ORDER: bool = false;

/// Permutes a polynomial in NTT domain from bitreversed to the custom order.
/// Only called if [`USE_NATIVE_NTT_CUSTOM_ORDER`] is set.
#[inline]
#[verus_spec(
    ensures
        final(_p)@ == old(_p)@,
)]
pub(crate) fn poly_permute_bitrev_to_custom(_p: &mut [i16; MLKEM_N]) {}

/// Forward NTT, in place.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_p)@ == old(_p)@,
)]
pub(crate) fn ntt_native(_p: &mut [i16; MLKEM_N]) -> NativeResult {
    NativeResult::Fallback
}

/// Inverse NTT with Montgomery factor, in place.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_p)@ == old(_p)@,
)]
pub(crate) fn intt_native(_p: &mut [i16; MLKEM_N]) -> NativeResult {
    NativeResult::Fallback
}

/// Reduction to unsigned canonical representatives, in place.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_p)@ == old(_p)@,
)]
pub(crate) fn poly_reduce_native(_p: &mut [i16; MLKEM_N]) -> NativeResult {
    NativeResult::Fallback
}

/// Conversion to Montgomery domain, in place.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_p)@ == old(_p)@,
)]
pub(crate) fn poly_tomont_native(_p: &mut [i16; MLKEM_N]) -> NativeResult {
    NativeResult::Fallback
}

/// Mulcache computation.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_cache)@ == old(_cache)@,
)]
pub(crate) fn poly_mulcache_compute_native(
    _cache: &mut [i16; MLKEM_N / 2],
    _poly: &[i16; MLKEM_N],
) -> NativeResult {
    NativeResult::Fallback
}

/// Scalar product of vectors of length 2 in NTT domain.
///
/// The elements of `a`, `b` and `b_cache` are contiguous: `Poly` has no padding.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_r)@ == old(_r)@,
)]
pub(crate) fn polyvec_basemul_acc_montgomery_cached_k2_native(
    _r: &mut [i16; MLKEM_N],
    _a: &[Poly; 2],
    _b: &[Poly; 2],
    _b_cache: &[PolyMulcache; 2],
) -> NativeResult {
    NativeResult::Fallback
}

/// Scalar product of vectors of length 3 in NTT domain.
///
/// The elements of `a`, `b` and `b_cache` are contiguous: `Poly` has no padding.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_r)@ == old(_r)@,
)]
pub(crate) fn polyvec_basemul_acc_montgomery_cached_k3_native(
    _r: &mut [i16; MLKEM_N],
    _a: &[Poly; 3],
    _b: &[Poly; 3],
    _b_cache: &[PolyMulcache; 3],
) -> NativeResult {
    NativeResult::Fallback
}

/// Scalar product of vectors of length 4 in NTT domain.
///
/// The elements of `a`, `b` and `b_cache` are contiguous: `Poly` has no padding.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_r)@ == old(_r)@,
)]
pub(crate) fn polyvec_basemul_acc_montgomery_cached_k4_native(
    _r: &mut [i16; MLKEM_N],
    _a: &[Poly; 4],
    _b: &[Poly; 4],
    _b_cache: &[PolyMulcache; 4],
) -> NativeResult {
    NativeResult::Fallback
}

/// Serialization of a polynomial with unsigned canonical coefficients.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_r)@ == old(_r)@,
)]
pub(crate) fn poly_tobytes_native(
    _r: &mut [u8; MLKEM_POLYBYTES],
    _a: &[i16; MLKEM_N],
) -> NativeResult {
    NativeResult::Fallback
}

/// De-serialization of a polynomial.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_a)@ == old(_a)@,
)]
pub(crate) fn poly_frombytes_native(
    _a: &mut [i16; MLKEM_N],
    _r: &[u8; MLKEM_POLYBYTES],
) -> NativeResult {
    NativeResult::Fallback
}

/// Rejection sampling of up to `len` coefficients from `buf`.
///
/// Returns their number, or `None` to fall back.
#[inline]
#[verus_spec(result =>
    ensures
        result is None,
        final(_r)@ == old(_r)@,
)]
pub(crate) fn rej_uniform_native(
    _r: &mut [i16; MLKEM_N],
    _len: usize,
    _buf: &[u8],
) -> Option<usize> {
    None
}

/// Compression to 4 bits per coefficient and serialization.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_r)@ == old(_r)@,
)]
pub(crate) fn poly_compress_d4_native(
    _r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D4],
    _a: &[i16; MLKEM_N],
) -> NativeResult {
    NativeResult::Fallback
}

/// De-serialization and decompression from 4 bits per coefficient.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_r)@ == old(_r)@,
)]
pub(crate) fn poly_decompress_d4_native(
    _r: &mut [i16; MLKEM_N],
    _a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D4],
) -> NativeResult {
    NativeResult::Fallback
}

/// Compression to 10 bits per coefficient and serialization.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_r)@ == old(_r)@,
)]
pub(crate) fn poly_compress_d10_native(
    _r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D10],
    _a: &[i16; MLKEM_N],
) -> NativeResult {
    NativeResult::Fallback
}

/// De-serialization and decompression from 10 bits per coefficient.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_r)@ == old(_r)@,
)]
pub(crate) fn poly_decompress_d10_native(
    _r: &mut [i16; MLKEM_N],
    _a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D10],
) -> NativeResult {
    NativeResult::Fallback
}

/// Compression to 5 bits per coefficient and serialization.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_r)@ == old(_r)@,
)]
pub(crate) fn poly_compress_d5_native(
    _r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D5],
    _a: &[i16; MLKEM_N],
) -> NativeResult {
    NativeResult::Fallback
}

/// De-serialization and decompression from 5 bits per coefficient.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_r)@ == old(_r)@,
)]
pub(crate) fn poly_decompress_d5_native(
    _r: &mut [i16; MLKEM_N],
    _a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D5],
) -> NativeResult {
    NativeResult::Fallback
}

/// Compression to 11 bits per coefficient and serialization.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_r)@ == old(_r)@,
)]
pub(crate) fn poly_compress_d11_native(
    _r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D11],
    _a: &[i16; MLKEM_N],
) -> NativeResult {
    NativeResult::Fallback
}

/// De-serialization and decompression from 11 bits per coefficient.
#[inline]
#[verus_spec(result =>
    ensures
        result == NativeResult::Fallback,
        final(_r)@ == old(_r)@,
)]
pub(crate) fn poly_decompress_d11_native(
    _r: &mut [i16; MLKEM_N],
    _a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D11],
) -> NativeResult {
    NativeResult::Fallback
}
