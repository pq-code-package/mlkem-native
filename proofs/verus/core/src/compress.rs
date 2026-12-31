// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Compression and serialization of polynomials; mirrors
//! `mlkem/src/compress.[ch]`, which has the specification of every function.

use crate::debug::*;
use crate::native::*;
use crate::params::*;
use crate::poly::*;
use crate::verify::*;
#[cfg(verus_only)]
use crate::{
    lemmas::{
        bits::*, compress::*, native_compress::*, packing::*, poly::storage_in_standard_order,
        views::*,
    },
    specs::{algebra::*, fips203::encoding::*},
};
#[cfg(verus_only)]
use vstd::prelude::*;

/// Compute round(u * 2 / MLKEM_Q).
///
/// `u` must be unsigned canonical.
#[inline]
#[verus_spec(result =>
    requires
        0 <= u < 3329,
    ensures
        result as int == Compress_d(zq(u as int), 1),
        result < 2,
)]
fn scalar_compress_d1(u: i16) -> u8 {
    /* Compute as follows:
     * ```
     * round(u * 2 / MLKEM_Q)
     *   = round(u * 2 * (2^31 / MLKEM_Q) / 2^31)
     *  ~= round(u * 2 * round(2^31 / MLKEM_Q) / 2^31)
     * ```
     */
    /* check-magic: 1290168 == 2 * round(2^31 / MLKEM_Q) */
    let d0 = u as u32 * 1290168;
    proof! { scalar_compress_d1_refines(u, (d0.wrapping_add(1u32 << 30) >> 31) as u8); }
    /* The addition wraps around for large values of u, as intended. */
    (d0.wrapping_add(1 << 30) >> 31) as u8 /* round(d0/2^31) */
}

/// Compute round(u * 16 / MLKEM_Q) % 16.
///
/// `u` must be unsigned canonical.
#[inline]
#[verus_spec(result =>
    requires
        0 <= u < 3329,
    ensures
        result as int == Compress_d(zq(u as int), 4),
        result < 16,
)]
fn scalar_compress_d4(u: i16) -> u8 {
    /* Compute as follows:
     * ```
     * round(u * 16 / MLKEM_Q)
     *   = round(u * 16 * (2^28 / MLKEM_Q) / 2^28)
     *  ~= round(u * 16 * round(2^28 / MLKEM_Q) / 2^28)
     * ```
     */
    /* check-magic: 1290160 == 16 * round(2^28 / MLKEM_Q) */
    let d0 = u as u32 * 1290160;
    proof! { scalar_compress_d4_refines(u, (d0.wrapping_add(1u32 << 27) >> 28) as u8); }
    /* The addition wraps around for large values of u, as intended. */
    (d0.wrapping_add(1 << 27) >> 28) as u8 /* round(d0/2^28) */
}

/// Compute round(u * MLKEM_Q / 16).
#[inline]
#[verus_spec(result =>
    requires
        u < 16,
    ensures
        zq(result as int) == Decompress_d(u as int, 4),
        0 <= result < 3329,
)]
fn scalar_decompress_d4(u: u8) -> i16 {
    proof! {
        pow2_values();
        assert(((u as u32 * 3329 + 8) as u32) >> 4 == (u as u32 * 3329 + 8) / 16) by (bit_vector)
            requires u < 16;
        scalar_decompress_refines(u as int, 4, (((u as u32 * 3329 + 8) as u32) >> 4) as i16);
    }
    /* The return value is in 0..MLKEM_Q-1, hence not altered by the
     * conversion to i16. */
    (((u32::from(u) * MLKEM_Q as u32) + 8) >> 4) as i16
}

/// Compute round(u * 32 / MLKEM_Q) % 32.
///
/// `u` must be unsigned canonical.
#[inline]
#[verus_spec(result =>
    requires
        0 <= u < 3329,
    ensures
        result as int == Compress_d(zq(u as int), 5),
        result < 32,
)]
fn scalar_compress_d5(u: i16) -> u8 {
    /* Compute as follows:
     * ```
     * round(u * 32 / MLKEM_Q)
     *   = round(u * 32 * (2^27 / MLKEM_Q) / 2^27)
     *  ~= round(u * 32 * round(2^27 / MLKEM_Q) / 2^27)
     * ```
     */
    /* check-magic: 1290176 == 2^5 * round(2^27 / MLKEM_Q) */
    let d0 = u as u32 * 1290176;
    proof! { scalar_compress_d5_refines(u, (d0.wrapping_add(1u32 << 26) >> 27) as u8); }
    /* The addition wraps around for large values of u, as intended. */
    (d0.wrapping_add(1 << 26) >> 27) as u8 /* round(d0/2^27) */
}

/// Compute round(u * MLKEM_Q / 32).
#[inline]
#[verus_spec(result =>
    requires
        u < 32,
    ensures
        zq(result as int) == Decompress_d(u as int, 5),
        0 <= result < 3329,
)]
fn scalar_decompress_d5(u: u8) -> i16 {
    proof! {
        pow2_values();
        assert(((u as u32 * 3329 + 16) as u32) >> 5 == (u as u32 * 3329 + 16) / 32) by (bit_vector)
            requires u < 32;
        scalar_decompress_refines(u as int, 5, (((u as u32 * 3329 + 16) as u32) >> 5) as i16);
    }
    /* The return value is in 0..MLKEM_Q-1, hence not altered by the
     * conversion to i16. */
    (((u32::from(u) * MLKEM_Q as u32) + 16) >> 5) as i16
}

/// Compute round(u * 1024 / MLKEM_Q) % 1024.
///
/// `u` must be unsigned canonical.
#[inline]
#[verus_spec(result =>
    requires
        0 <= u < 3329,
    ensures
        result as int == Compress_d(zq(u as int), 10),
        result < 1024,
)]
fn scalar_compress_d10(u: i16) -> u16 {
    /* Compute as follows:
     * ```
     * round(u * 1024 / MLKEM_Q)
     *   = round(u * 1024 * (2^33 / MLKEM_Q) / 2^33)
     *  ~= round(u * 1024 * round(2^33 / MLKEM_Q) / 2^33)
     * ```
     */
    /* check-magic: 2642263040 == 2^10 * round(2^33 / MLKEM_Q) */
    let mut d0 = u as u64 * 2642263040;
    proof! { assert(1u64 << 32 == 0x1_0000_0000) by (bit_vector); }
    d0 = (d0 + (1 << 32)) >> 33; /* round(d0/2^33) */
    proof! { scalar_compress_d10_refines(u, (d0 & 0x3FF) as u16); }
    (d0 & 0x3FF) as u16
}

/// Compute round(u * MLKEM_Q / 1024).
#[inline]
#[verus_spec(result =>
    requires
        u < 1024,
    ensures
        zq(result as int) == Decompress_d(u as int, 10),
        0 <= result < 3329,
)]
fn scalar_decompress_d10(u: u16) -> i16 {
    proof! {
        pow2_values();
        assert(((u as u32 * 3329 + 512) as u32) >> 10 == (u as u32 * 3329 + 512) / 1024)
            by (bit_vector)
            requires u < 1024;
        scalar_decompress_refines(u as int, 10, (((u as u32 * 3329 + 512) as u32) >> 10) as i16);
    }
    /* The return value is in 0..MLKEM_Q-1, hence not altered by the
     * conversion to i16. */
    (((u32::from(u) * MLKEM_Q as u32) + 512) >> 10) as i16
}

/// Compute round(u * 2048 / MLKEM_Q) % 2048.
///
/// `u` must be unsigned canonical.
#[inline]
#[verus_spec(result =>
    requires
        0 <= u < 3329,
    ensures
        result as int == Compress_d(zq(u as int), 11),
        result < 2048,
)]
fn scalar_compress_d11(u: i16) -> u16 {
    /* Compute as follows:
     * ```
     * round(u * 2048 / MLKEM_Q)
     *   = round(u * 2048 * (2^33 / MLKEM_Q) / 2^33)
     *  ~= round(u * 2048 * round(2^33 / MLKEM_Q) / 2^33)
     * ```
     */
    /* check-magic: 5284526080 == 2^11 * round(2^33 / MLKEM_Q) */
    let mut d0 = u as u64 * 5284526080;
    proof! { assert(1u64 << 32 == 0x1_0000_0000) by (bit_vector); }
    d0 = (d0 + (1 << 32)) >> 33; /* round(d0/2^33) */
    proof! { scalar_compress_d11_refines(u, (d0 & 0x7FF) as u16); }
    (d0 & 0x7FF) as u16
}

/// Compute round(u * MLKEM_Q / 2048).
#[inline]
#[verus_spec(result =>
    requires
        u < 2048,
    ensures
        zq(result as int) == Decompress_d(u as int, 11),
        0 <= result < 3329,
)]
fn scalar_decompress_d11(u: u16) -> i16 {
    proof! {
        pow2_values();
        assert(((u as u32 * 3329 + 1024) as u32) >> 11 == (u as u32 * 3329 + 1024) / 2048)
            by (bit_vector)
            requires u < 2048;
        scalar_decompress_refines(u as int, 11, (((u as u32 * 3329 + 1024) as u32) >> 11) as i16);
    }
    /* The return value is in 0..MLKEM_Q-1, hence not altered by the
     * conversion to i16. */
    (((u32::from(u) * MLKEM_Q as u32) + 1024) >> 11) as i16
}

#[verus_spec(
    requires
        poly_bound(*a, 0, 3329),
    ensures
        final(r)@ == ByteEncode_d(compress_polynomial(poly_view(*a), 4), 4),
)]
pub(crate) fn poly_compress_d4_c(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D4], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    proof! { compress_progress_init(r@, *a, 4); }

    #[verus_spec(
        invariant
            poly_bound(*a, 0, 3329),
            compress_progress(r@, *a, 4, 4 * i),
    )]
    for i in 0..MLKEM_N / 8 {
        let mut t = [0u8; 8];
        #[verus_spec(
            invariant
                i < 32,
                poly_bound(*a, 0, 3329),
                forall|m: int| 0 <= m < j ==> #[trigger] t@[m] < 16
                    && t@[m] as int == Compress_d(zq(a.coeffs@[8 * i + m] as int), 4),
        )]
        for j in 0..8 {
            t[j] = scalar_compress_d4(a.coeffs[8 * i + j]);
        }
        proof_decl! { let ghost before = r@; }

        /* All t[i] are 4-bit wide, so the shifts don't lose bits. */
        r[i * 4] = t[0] | (t[1] << 4);
        r[i * 4 + 1] = t[2] | (t[3] << 4);
        r[i * 4 + 2] = t[4] | (t[5] << 4);
        r[i * 4 + 3] = t[6] | (t[7] << 4);
        proof! { compress_d4_block(before, r@, *a, i as int, t@); }
    }
    proof! { compress_progress_refines(r@, *a, 4); }
}

/// Compression (4 bits) and subsequent serialization of a polynomial.
///
/// The coefficients of `a` must be unsigned canonical.
#[verus_spec(
    requires
        poly_bound(*a, 0, 3329),
    ensures
        final(r)@ == ByteEncode_d(compress_polynomial(poly_view(*a), 4), 4),
)]
pub(crate) fn poly_compress_d4(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D4], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    let ret = poly_compress_d4_native(r, &a.coeffs);
    if ret == NativeResult::Success {
        proof! { compress_native_refines(4, a.coeffs@, r@); }
        return;
    }

    poly_compress_d4_c(r, a);
}

#[verus_spec(
    requires
        poly_bound(*a, 0, 3329),
    ensures
        final(r)@ == ByteEncode_d(compress_polynomial(poly_view(*a), 10), 10),
)]
pub(crate) fn poly_compress_d10_c(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D10], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    proof! { compress_progress_init(r@, *a, 10); }

    #[verus_spec(
        invariant
            poly_bound(*a, 0, 3329),
            compress_progress(r@, *a, 10, 5 * j),
    )]
    for j in 0..MLKEM_N / 4 {
        let mut t = [0u16; 4];
        #[verus_spec(
            invariant
                j < 64,
                poly_bound(*a, 0, 3329),
                forall|m: int| 0 <= m < k ==> #[trigger] t@[m] < 1024
                    && t@[m] as int == Compress_d(zq(a.coeffs@[4 * j + m] as int), 10),
        )]
        for k in 0..4 {
            t[k] = scalar_compress_d10(a.coeffs[4 * j + k]);
        }
        proof_decl! { let ghost before = r@; }

        /*
         * Make all truncation explicit. No data is being
         * truncated for the LHS's since each t[i] is 10-bit in size.
         */
        r[5 * j] = (t[0] & 0xFF) as u8;
        r[5 * j + 1] = ((t[0] >> 8) | ((t[1] << 2) & 0xFF)) as u8;
        r[5 * j + 2] = ((t[1] >> 6) | ((t[2] << 4) & 0xFF)) as u8;
        r[5 * j + 3] = ((t[2] >> 4) | ((t[3] << 6) & 0xFF)) as u8;
        r[5 * j + 4] = (t[3] >> 2) as u8;
        proof! { compress_d10_block(before, r@, *a, j as int, t@); }
    }
    proof! { compress_progress_refines(r@, *a, 10); }
}

/// Compression (10 bits) and subsequent serialization of a polynomial.
///
/// The coefficients of `a` must be unsigned canonical.
#[verus_spec(
    requires
        poly_bound(*a, 0, 3329),
    ensures
        final(r)@ == ByteEncode_d(compress_polynomial(poly_view(*a), 10), 10),
)]
pub(crate) fn poly_compress_d10(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D10], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    let ret = poly_compress_d10_native(r, &a.coeffs);
    if ret == NativeResult::Success {
        proof! { compress_native_refines(10, a.coeffs@, r@); }
        return;
    }

    poly_compress_d10_c(r, a);
}

#[verus_spec(
    ensures
        poly_view(*final(r)) == decompress_polynomial(ByteDecode_d(a@, 4), 4),
        poly_bound(*final(r), 0, 3329),
)]
pub(crate) fn poly_decompress_d4_c(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D4]) {
    #[verus_spec(
        invariant
            decompress_progress(r.coeffs@, a@, 4, 2 * i),
    )]
    for i in 0..MLKEM_N / 2 {
        proof! {
            decompress_d4_block(
                a@, i as int, seq![a@[i as int] & 0xF, (a@[i as int] >> 4) & 0xF],
            );
        }
        r.coeffs[2 * i] = scalar_decompress_d4(a[i] & 0xF);
        r.coeffs[2 * i + 1] = scalar_decompress_d4((a[i] >> 4) & 0xF);
    }

    proof! { decompress_refines(*r, a@, 4); }
    assert_bound(&r.coeffs, 0, MLKEM_Q);
}

/// De-serialization and subsequent decompression (4 bits) of a polynomial;
/// approximate inverse of poly_compress_d4. The coefficients of `r` are
/// unsigned canonical.
#[verus_spec(
    ensures
        poly_view(*final(r)) == decompress_polynomial(ByteDecode_d(a@, 4), 4),
        poly_bound(*final(r), 0, 3329),
)]
pub(crate) fn poly_decompress_d4(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D4]) {
    let ret = poly_decompress_d4_native(&mut r.coeffs, a);
    if ret == NativeResult::Success {
        proof! { decompress_native_refines(4, a@, r.coeffs@); }
        assert_bound(&r.coeffs, 0, MLKEM_Q);
        return;
    }

    poly_decompress_d4_c(r, a);
}

#[verus_spec(
    ensures
        poly_view(*final(r)) == decompress_polynomial(ByteDecode_d(a@, 10), 10),
        poly_bound(*final(r), 0, 3329),
)]
pub(crate) fn poly_decompress_d10_c(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D10]) {
    #[verus_spec(
        invariant
            decompress_progress(r.coeffs@, a@, 10, 4 * j),
    )]
    for j in 0..MLKEM_N / 4 {
        let mut t = [0u16; 4];
        let base = &a[5 * j..5 * j + 5];

        t[0] = 0x3FF & (u16::from(base[0]) | (u16::from(base[1]) << 8));
        t[1] = 0x3FF & ((u16::from(base[1]) >> 2) | (u16::from(base[2]) << 6));
        t[2] = 0x3FF & ((u16::from(base[2]) >> 4) | (u16::from(base[3]) << 4));
        t[3] = 0x3FF & ((u16::from(base[3]) >> 6) | (u16::from(base[4]) << 2));
        proof! {
            pow2_values();
            decompress_d10_block(a@, j as int, t@);
        }

        #[verus_spec(
            invariant
                j < 64,
                pow2(10) == 1024,
                decoded_block(a@, 10, 4 * j as int, t@),
                decompress_progress(r.coeffs@, a@, 10, 4 * j + k),
        )]
        for k in 0..4 {
            r.coeffs[4 * j + k] = scalar_decompress_d10(t[k]);
        }
    }

    proof! { decompress_refines(*r, a@, 10); }
    assert_bound(&r.coeffs, 0, MLKEM_Q);
}

/// De-serialization and subsequent decompression (10 bits) of a polynomial;
/// approximate inverse of poly_compress_d10. The coefficients of `r` are
/// unsigned canonical.
#[verus_spec(
    ensures
        poly_view(*final(r)) == decompress_polynomial(ByteDecode_d(a@, 10), 10),
        poly_bound(*final(r), 0, 3329),
)]
pub(crate) fn poly_decompress_d10(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D10]) {
    let ret = poly_decompress_d10_native(&mut r.coeffs, a);
    if ret == NativeResult::Success {
        proof! { decompress_native_refines(10, a@, r.coeffs@); }
        assert_bound(&r.coeffs, 0, MLKEM_Q);
        return;
    }

    poly_decompress_d10_c(r, a);
}

#[verus_spec(
    requires
        poly_bound(*a, 0, 3329),
    ensures
        final(r)@ == ByteEncode_d(compress_polynomial(poly_view(*a), 5), 5),
)]
pub(crate) fn poly_compress_d5_c(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D5], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    proof! { compress_progress_init(r@, *a, 5); }

    #[verus_spec(
        invariant
            poly_bound(*a, 0, 3329),
            compress_progress(r@, *a, 5, 5 * i),
    )]
    for i in 0..MLKEM_N / 8 {
        let mut t = [0u8; 8];
        #[verus_spec(
            invariant
                i < 32,
                poly_bound(*a, 0, 3329),
                forall|m: int| 0 <= m < j ==> #[trigger] t@[m] < 32
                    && t@[m] as int == Compress_d(zq(a.coeffs@[8 * i + m] as int), 5),
        )]
        for j in 0..8 {
            t[j] = scalar_compress_d5(a.coeffs[8 * i + j]);
        }
        proof_decl! { let ghost before = r@; }

        r[i * 5] = t[0] | (t[1] << 5);
        r[i * 5 + 1] = (t[1] >> 3) | (t[2] << 2) | (t[3] << 7);
        r[i * 5 + 2] = (t[3] >> 1) | (t[4] << 4);
        r[i * 5 + 3] = (t[4] >> 4) | (t[5] << 1) | (t[6] << 6);
        r[i * 5 + 4] = (t[6] >> 2) | (t[7] << 3);
        proof! { compress_d5_block(before, r@, *a, i as int, t@); }
    }
    proof! { compress_progress_refines(r@, *a, 5); }
}

/// Compression (5 bits) and subsequent serialization of a polynomial.
///
/// The coefficients of `a` must be unsigned canonical.
#[verus_spec(
    requires
        poly_bound(*a, 0, 3329),
    ensures
        final(r)@ == ByteEncode_d(compress_polynomial(poly_view(*a), 5), 5),
)]
pub(crate) fn poly_compress_d5(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D5], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    let ret = poly_compress_d5_native(r, &a.coeffs);
    if ret == NativeResult::Success {
        proof! { compress_native_refines(5, a.coeffs@, r@); }
        return;
    }

    poly_compress_d5_c(r, a);
}

#[verus_spec(
    requires
        poly_bound(*a, 0, 3329),
    ensures
        final(r)@ == ByteEncode_d(compress_polynomial(poly_view(*a), 11), 11),
)]
pub(crate) fn poly_compress_d11_c(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D11], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    proof! { compress_progress_init(r@, *a, 11); }

    #[verus_spec(
        invariant
            poly_bound(*a, 0, 3329),
            compress_progress(r@, *a, 11, 11 * j),
    )]
    for j in 0..MLKEM_N / 8 {
        let mut t = [0u16; 8];
        #[verus_spec(
            invariant
                j < 32,
                poly_bound(*a, 0, 3329),
                forall|m: int| 0 <= m < k ==> #[trigger] t@[m] < 2048
                    && t@[m] as int == Compress_d(zq(a.coeffs@[8 * j + m] as int), 11),
        )]
        for k in 0..8 {
            t[k] = scalar_compress_d11(a.coeffs[8 * j + k]);
        }
        proof_decl! { let ghost before = r@; }

        /*
         * Make all truncation explicit. No data is being
         * truncated for the LHS's since each t[i] is 11-bit in size.
         */
        r[11 * j] = (t[0] & 0xFF) as u8;
        r[11 * j + 1] = ((t[0] >> 8) | ((t[1] << 3) & 0xFF)) as u8;
        r[11 * j + 2] = ((t[1] >> 5) | ((t[2] << 6) & 0xFF)) as u8;
        r[11 * j + 3] = ((t[2] >> 2) & 0xFF) as u8;
        r[11 * j + 4] = ((t[2] >> 10) | ((t[3] << 1) & 0xFF)) as u8;
        r[11 * j + 5] = ((t[3] >> 7) | ((t[4] << 4) & 0xFF)) as u8;
        r[11 * j + 6] = ((t[4] >> 4) | ((t[5] << 7) & 0xFF)) as u8;
        r[11 * j + 7] = ((t[5] >> 1) & 0xFF) as u8;
        r[11 * j + 8] = ((t[5] >> 9) | ((t[6] << 2) & 0xFF)) as u8;
        r[11 * j + 9] = ((t[6] >> 6) | ((t[7] << 5) & 0xFF)) as u8;
        r[11 * j + 10] = (t[7] >> 3) as u8;
        proof! { compress_d11_block(before, r@, *a, j as int, t@); }
    }
    proof! { compress_progress_refines(r@, *a, 11); }
}

/// Compression (11 bits) and subsequent serialization of a polynomial.
///
/// The coefficients of `a` must be unsigned canonical.
#[verus_spec(
    requires
        poly_bound(*a, 0, 3329),
    ensures
        final(r)@ == ByteEncode_d(compress_polynomial(poly_view(*a), 11), 11),
)]
pub(crate) fn poly_compress_d11(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D11], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    let ret = poly_compress_d11_native(r, &a.coeffs);
    if ret == NativeResult::Success {
        proof! { compress_native_refines(11, a.coeffs@, r@); }
        return;
    }

    poly_compress_d11_c(r, a);
}

#[verus_spec(
    ensures
        poly_view(*final(r)) == decompress_polynomial(ByteDecode_d(a@, 5), 5),
        poly_bound(*final(r), 0, 3329),
)]
pub(crate) fn poly_decompress_d5_c(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D5]) {
    #[verus_spec(
        invariant
            decompress_progress(r.coeffs@, a@, 5, 8 * i),
    )]
    for i in 0..MLKEM_N / 8 {
        let mut t = [0u8; 8];
        let offset = i * 5;
        /*
         * Decompress 5 8-bit bytes (so 40 bits) into
         * 8 5-bit values stored in t[]
         */
        t[0] = 0x1F & a[offset];
        t[1] = 0x1F & ((a[offset] >> 5) | (a[offset + 1] << 3));
        t[2] = 0x1F & (a[offset + 1] >> 2);
        t[3] = 0x1F & ((a[offset + 1] >> 7) | (a[offset + 2] << 1));
        t[4] = 0x1F & ((a[offset + 2] >> 4) | (a[offset + 3] << 4));
        t[5] = 0x1F & (a[offset + 3] >> 1);
        t[6] = 0x1F & ((a[offset + 3] >> 6) | (a[offset + 4] << 2));
        t[7] = 0x1F & (a[offset + 4] >> 3);
        proof! {
            pow2_values();
            decompress_d5_block(a@, i as int, t@);
        }

        /* and copy to the correct slice in r[] */
        #[verus_spec(
            invariant
                i < 32,
                pow2(5) == 32,
                decoded_block(a@, 5, 8 * i as int, t@),
                decompress_progress(r.coeffs@, a@, 5, 8 * i + j),
        )]
        for j in 0..8 {
            r.coeffs[8 * i + j] = scalar_decompress_d5(t[j]);
        }
    }

    proof! { decompress_refines(*r, a@, 5); }
    assert_bound(&r.coeffs, 0, MLKEM_Q);
}

/// De-serialization and subsequent decompression (5 bits) of a polynomial;
/// approximate inverse of poly_compress_d5. The coefficients of `r` are
/// unsigned canonical.
#[verus_spec(
    ensures
        poly_view(*final(r)) == decompress_polynomial(ByteDecode_d(a@, 5), 5),
        poly_bound(*final(r), 0, 3329),
)]
pub(crate) fn poly_decompress_d5(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D5]) {
    let ret = poly_decompress_d5_native(&mut r.coeffs, a);
    if ret == NativeResult::Success {
        proof! { decompress_native_refines(5, a@, r.coeffs@); }
        assert_bound(&r.coeffs, 0, MLKEM_Q);
        return;
    }

    poly_decompress_d5_c(r, a);
}

#[verus_spec(
    ensures
        poly_view(*final(r)) == decompress_polynomial(ByteDecode_d(a@, 11), 11),
        poly_bound(*final(r), 0, 3329),
)]
pub(crate) fn poly_decompress_d11_c(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D11]) {
    #[verus_spec(
        invariant
            decompress_progress(r.coeffs@, a@, 11, 8 * j),
    )]
    for j in 0..MLKEM_N / 8 {
        let mut t = [0u16; 8];
        let base = &a[11 * j..11 * j + 11];

        t[0] = 0x7FF & (u16::from(base[0]) | (u16::from(base[1]) << 8));
        t[1] = 0x7FF & ((u16::from(base[1]) >> 3) | (u16::from(base[2]) << 5));
        t[2] = 0x7FF
            & ((u16::from(base[2]) >> 6) | (u16::from(base[3]) << 2) | (u16::from(base[4]) << 10));
        t[3] = 0x7FF & ((u16::from(base[4]) >> 1) | (u16::from(base[5]) << 7));
        t[4] = 0x7FF & ((u16::from(base[5]) >> 4) | (u16::from(base[6]) << 4));
        t[5] = 0x7FF
            & ((u16::from(base[6]) >> 7) | (u16::from(base[7]) << 1) | (u16::from(base[8]) << 9));
        t[6] = 0x7FF & ((u16::from(base[8]) >> 2) | (u16::from(base[9]) << 6));
        t[7] = 0x7FF & ((u16::from(base[9]) >> 5) | (u16::from(base[10]) << 3));
        proof! {
            pow2_values();
            decompress_d11_block(a@, j as int, t@);
        }

        #[verus_spec(
            invariant
                j < 32,
                pow2(11) == 2048,
                decoded_block(a@, 11, 8 * j as int, t@),
                decompress_progress(r.coeffs@, a@, 11, 8 * j + k),
        )]
        for k in 0..8 {
            r.coeffs[8 * j + k] = scalar_decompress_d11(t[k]);
        }
    }

    proof! { decompress_refines(*r, a@, 11); }
    assert_bound(&r.coeffs, 0, MLKEM_Q);
}

/// De-serialization and subsequent decompression (11 bits) of a polynomial;
/// approximate inverse of poly_compress_d11. The coefficients of `r` are
/// unsigned canonical.
#[verus_spec(
    ensures
        poly_view(*final(r)) == decompress_polynomial(ByteDecode_d(a@, 11), 11),
        poly_bound(*final(r), 0, 3329),
)]
pub(crate) fn poly_decompress_d11(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D11]) {
    let ret = poly_decompress_d11_native(&mut r.coeffs, a);
    if ret == NativeResult::Success {
        proof! { decompress_native_refines(11, a@, r.coeffs@); }
        assert_bound(&r.coeffs, 0, MLKEM_Q);
        return;
    }

    poly_decompress_d11_c(r, a);
}

#[verus_spec(
    requires
        poly_bound(*a, 0, 3329),
    ensures
        final(r)@ == ByteEncode_d(residues(poly_view(*a)), 12),
)]
pub(crate) fn poly_tobytes_c(r: &mut [u8; MLKEM_POLYBYTES], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    
    #[verus_spec(
        invariant
            poly_bound(*a, 0, 3329),
            encode_progress(r@, residues(poly_view(*a)), 12, 3 * i),
    )]
    for i in 0..MLKEM_N / 2 {
        proof_decl! { let ghost before = r@; }
        /* The conversion to u16 is safe since we assume that
         * the coefficients of `a` are non-negative. */
        let t0 = a.coeffs[2 * i] as u16;
        let t1 = a.coeffs[2 * i + 1] as u16;
        /*
         * t0 and t1 are both < MLKEM_Q, so contain at most 12 bits each of
         * significant data, so these can be packed into 24 bits or exactly
         * 3 bytes, as follows.
         */

        /* Least significant bits 0 - 7 of t0. */
        r[3 * i] = (t0 & 0xFF) as u8;

        /*
         * Most significant bits 8 - 11 of t0 become the least significant
         * nibble of the second byte. The least significant 4 bits
         * of t1 become the upper nibble of the second byte.
         */
        r[3 * i + 1] = ((t0 >> 8) | ((t1 << 4) & 0xF0)) as u8;

        /* Bits 4 - 11 of t1 become the third byte. */
        r[3 * i + 2] = (t1 >> 4) as u8;
        proof! { tobytes_block(before, r@, *a, i as int, t0, t1); }
    }
    proof! { encode_progress_refines(r@, residues(poly_view(*a)), 12); }
}

/// Serialization of a polynomial.
///
/// The coefficients of `a` must be unsigned canonical.
#[verus_spec(
    requires
        poly_bound(*a, 0, 3329),
    ensures
        final(r)@ == ByteEncode_d(residues(poly_ntt_view(*a)), 12),
)]
pub(crate) fn poly_tobytes(r: &mut [u8; MLKEM_POLYBYTES], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    let ret = poly_tobytes_native(r, &a.coeffs);
    if ret == NativeResult::Success {
        proof! {
            #[cfg(any(mlk_arith_backend_x86_64_default, mlk_arith_backend_aarch64))]
            tobytes_native_refines(a.coeffs@, r@);
        }
        return;
    }

    proof! { storage_in_standard_order(a.coeffs@); }
    poly_tobytes_c(r, a);
}

#[verus_spec(
    ensures
        poly_view(*final(r)) == polynomial_from_ints(ByteDecode_d(a@, 12)),
        poly_bound(*final(r), 0, 4096),
)]
pub(crate) fn poly_frombytes_c(r: &mut Poly, a: &[u8; MLKEM_POLYBYTES]) {
    #[verus_spec(
        invariant
            forall|k: int| 0 <= k < 2 * i ==>
                #[trigger] r.coeffs@[k] as int == decoded_int(a@, 12, k),
    )]
    for i in 0..MLKEM_N / 2 {
        let t0 = i16::from(a[3 * i]);
        let t1 = i16::from(a[3 * i + 1]);
        let t2 = i16::from(a[3 * i + 2]);
        proof! { frombytes_block(a@, i as int, t0, t1, t2); }
        r.coeffs[2 * i] = t0 | ((t1 << 8) & 0xFFF);
        r.coeffs[2 * i + 1] = (t1 >> 4) | (t2 << 4);
    }

    proof! { frombytes_refines(*r, a@); }

    /* Note that the coefficients are not canonical */
    assert_bound(&r.coeffs, 0, MLKEM_UINT12_LIMIT);
}

/// De-serialization of a polynomial; inverse of poly_tobytes. The
/// coefficients of `r` are in 0 .. 4095.
#[verus_spec(
    ensures
        poly_ntt_view(*final(r)) == polynomial_from_ints(ByteDecode_d(a@, 12)),
        poly_bound(*final(r), 0, 4096),
)]
pub(crate) fn poly_frombytes(r: &mut Poly, a: &[u8; MLKEM_POLYBYTES]) {
    let ret = poly_frombytes_native(&mut r.coeffs, a);
    if ret == NativeResult::Success {
        proof! {
            #[cfg(any(mlk_arith_backend_x86_64_default, mlk_arith_backend_aarch64))]
            frombytes_native_refines(a@, r.coeffs@);
        }
        assert_bound(&r.coeffs, 0, MLKEM_UINT12_LIMIT);
        return;
    }

    poly_frombytes_c(r, a);
    proof! { storage_in_standard_order(r.coeffs@); }
}

const _: () = assert!(
    MLKEM_INDCPA_MSGBYTES == MLKEM_N / 8,
    "MLKEM_INDCPA_MSGBYTES must be equal to MLKEM_N/8 bytes!"
);

/// Convert a 32-byte message to a polynomial.
#[verus_spec(
    ensures
        poly_view(*final(r)) == decompress_polynomial(ByteDecode_d(msg@, 1), 1),
        poly_bound(*final(r), 0, 3329),
)]
pub(crate) fn poly_frommsg(r: &mut Poly, msg: &[u8; MLKEM_INDCPA_MSGBYTES]) {
    #[verus_spec(
        invariant
            decompress_progress(r.coeffs@, msg@, 1, 8 * i),
    )]
    for i in 0..MLKEM_N / 8 {
        #[verus_spec(
            invariant
                i < 32,
                decompress_progress(r.coeffs@, msg@, 1, 8 * i + j),
        )]
        for j in 0..8 {
            proof! { decompress_d1_message_bit(msg@, i as int, j); }
            /* ct_sel_int16(MLKEM_Q_HALF, 0, b) is `Decompress_1(b != 0)`
             * as per @[FIPS203, Eq (4.8)]. */

            /* Prevent the compiler from recognizing this as a bit selection */
            let mask = value_barrier_u8(1 << j);
            r.coeffs[8 * i + j] = ct_sel_int16(MLKEM_Q_HALF as i16, 0, u16::from(msg[i] & mask));
        }
    }
    proof! { decompress_refines(*r, msg@, 1); }
    assert_abs_bound(&r.coeffs, MLKEM_Q);
}

/// Convert a polynomial to a 32-byte message.
///
/// The coefficients of `r` must be unsigned canonical.
#[verus_spec(
    requires
        poly_bound(*r, 0, 3329),
    ensures
        final(msg)@ == ByteEncode_d(compress_polynomial(poly_view(*r), 1), 1),
)]
pub(crate) fn poly_tomsg(msg: &mut [u8; MLKEM_INDCPA_MSGBYTES], r: &Poly) {
    assert_bound(&r.coeffs, 0, MLKEM_Q);
    proof! { compress_progress_init(msg@, *r, 1); }

    #[verus_spec(
        invariant
            poly_bound(*r, 0, 3329),
            compress_progress(msg@, *r, 1, i as int),
    )]
    for i in 0..MLKEM_N / 8 {
        proof_decl! { let ghost before = msg@; }
        msg[i] = 0;
        proof! { message_byte_init(*r, i as int); }
        #[verus_spec(
            invariant
                i < 32,
                poly_bound(*r, 0, 3329),
                msg@ == before.update(i as int, msg@[i as int]),
                message_byte(*r, i as int, msg@[i as int], j as int),
        )]
        for j in 0..8 {
            let t = scalar_compress_d1(r.coeffs[8 * i + j]);
            proof! { message_byte_step(*r, i as int, j, msg@[i as int], t); }
            msg[i] |= t << j;
        }
        proof! { compress_d1_block(before, msg@, *r, i as int); }
    }
    proof! { compress_progress_refines(msg@, *r, 1); }
}
