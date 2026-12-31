// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Compression and serialization of polynomials; mirrors
//! `mlkem/src/compress.[ch]`, which has the specification of every function.

use crate::debug::*;
use crate::native::*;
use crate::params::*;
use crate::poly::*;
use crate::verify::*;

/// Compute round(u * 2 / MLKEM_Q).
///
/// `u` must be unsigned canonical.
#[inline]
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
    /* The addition wraps around for large values of u, as intended. */
    (d0.wrapping_add(1 << 30) >> 31) as u8 /* round(d0/2^31) */
}

/// Compute round(u * 16 / MLKEM_Q) % 16.
///
/// `u` must be unsigned canonical.
#[inline]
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
    /* The addition wraps around for large values of u, as intended. */
    (d0.wrapping_add(1 << 27) >> 28) as u8 /* round(d0/2^28) */
}

/// Compute round(u * MLKEM_Q / 16).
#[inline]
fn scalar_decompress_d4(u: u8) -> i16 {
    /* The return value is in 0..MLKEM_Q-1, hence not altered by the
     * conversion to i16. */
    (((u32::from(u) * MLKEM_Q as u32) + 8) >> 4) as i16
}

/// Compute round(u * 32 / MLKEM_Q) % 32.
///
/// `u` must be unsigned canonical.
#[inline]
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
    /* The addition wraps around for large values of u, as intended. */
    (d0.wrapping_add(1 << 26) >> 27) as u8 /* round(d0/2^27) */
}

/// Compute round(u * MLKEM_Q / 32).
#[inline]
fn scalar_decompress_d5(u: u8) -> i16 {
    /* The return value is in 0..MLKEM_Q-1, hence not altered by the
     * conversion to i16. */
    (((u32::from(u) * MLKEM_Q as u32) + 16) >> 5) as i16
}

/// Compute round(u * 1024 / MLKEM_Q) % 1024.
///
/// `u` must be unsigned canonical.
#[inline]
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
    d0 = (d0 + (1 << 32)) >> 33; /* round(d0/2^33) */
    (d0 & 0x3FF) as u16
}

/// Compute round(u * MLKEM_Q / 1024).
#[inline]
fn scalar_decompress_d10(u: u16) -> i16 {
    /* The return value is in 0..MLKEM_Q-1, hence not altered by the
     * conversion to i16. */
    (((u32::from(u) * MLKEM_Q as u32) + 512) >> 10) as i16
}

/// Compute round(u * 2048 / MLKEM_Q) % 2048.
///
/// `u` must be unsigned canonical.
#[inline]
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
    d0 = (d0 + (1 << 32)) >> 33; /* round(d0/2^33) */
    (d0 & 0x7FF) as u16
}

/// Compute round(u * MLKEM_Q / 2048).
#[inline]
fn scalar_decompress_d11(u: u16) -> i16 {
    /* The return value is in 0..MLKEM_Q-1, hence not altered by the
     * conversion to i16. */
    (((u32::from(u) * MLKEM_Q as u32) + 1024) >> 11) as i16
}

pub(crate) fn poly_compress_d4_c(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D4], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);

    for i in 0..MLKEM_N / 8 {
        let mut t = [0u8; 8];
        for j in 0..8 {
            t[j] = scalar_compress_d4(a.coeffs[8 * i + j]);
        }

        /* All t[i] are 4-bit wide, so the shifts don't lose bits. */
        r[i * 4] = t[0] | (t[1] << 4);
        r[i * 4 + 1] = t[2] | (t[3] << 4);
        r[i * 4 + 2] = t[4] | (t[5] << 4);
        r[i * 4 + 3] = t[6] | (t[7] << 4);
    }
}

/// Compression (4 bits) and subsequent serialization of a polynomial.
///
/// The coefficients of `a` must be unsigned canonical.
pub(crate) fn poly_compress_d4(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D4], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    let ret = poly_compress_d4_native(r, &a.coeffs);
    if ret == NativeResult::Success {
        return;
    }

    poly_compress_d4_c(r, a);
}

pub(crate) fn poly_compress_d10_c(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D10], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);

    for j in 0..MLKEM_N / 4 {
        let mut t = [0u16; 4];
        for k in 0..4 {
            t[k] = scalar_compress_d10(a.coeffs[4 * j + k]);
        }

        /*
         * Make all truncation explicit. No data is being
         * truncated for the LHS's since each t[i] is 10-bit in size.
         */
        r[5 * j] = (t[0] & 0xFF) as u8;
        r[5 * j + 1] = ((t[0] >> 8) | ((t[1] << 2) & 0xFF)) as u8;
        r[5 * j + 2] = ((t[1] >> 6) | ((t[2] << 4) & 0xFF)) as u8;
        r[5 * j + 3] = ((t[2] >> 4) | ((t[3] << 6) & 0xFF)) as u8;
        r[5 * j + 4] = (t[3] >> 2) as u8;
    }
}

/// Compression (10 bits) and subsequent serialization of a polynomial.
///
/// The coefficients of `a` must be unsigned canonical.
pub(crate) fn poly_compress_d10(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D10], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    let ret = poly_compress_d10_native(r, &a.coeffs);
    if ret == NativeResult::Success {
        return;
    }

    poly_compress_d10_c(r, a);
}

pub(crate) fn poly_decompress_d4_c(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D4]) {
    for i in 0..MLKEM_N / 2 {
        r.coeffs[2 * i] = scalar_decompress_d4(a[i] & 0xF);
        r.coeffs[2 * i + 1] = scalar_decompress_d4((a[i] >> 4) & 0xF);
    }

    assert_bound(&r.coeffs, 0, MLKEM_Q);
}

/// De-serialization and subsequent decompression (4 bits) of a polynomial;
/// approximate inverse of poly_compress_d4. The coefficients of `r` are
/// unsigned canonical.
pub(crate) fn poly_decompress_d4(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D4]) {
    let ret = poly_decompress_d4_native(&mut r.coeffs, a);
    if ret == NativeResult::Success {
        assert_bound(&r.coeffs, 0, MLKEM_Q);
        return;
    }

    poly_decompress_d4_c(r, a);
}

pub(crate) fn poly_decompress_d10_c(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D10]) {
    for j in 0..MLKEM_N / 4 {
        let mut t = [0u16; 4];
        let base = &a[5 * j..5 * j + 5];

        t[0] = 0x3FF & (u16::from(base[0]) | (u16::from(base[1]) << 8));
        t[1] = 0x3FF & ((u16::from(base[1]) >> 2) | (u16::from(base[2]) << 6));
        t[2] = 0x3FF & ((u16::from(base[2]) >> 4) | (u16::from(base[3]) << 4));
        t[3] = 0x3FF & ((u16::from(base[3]) >> 6) | (u16::from(base[4]) << 2));

        for k in 0..4 {
            r.coeffs[4 * j + k] = scalar_decompress_d10(t[k]);
        }
    }

    assert_bound(&r.coeffs, 0, MLKEM_Q);
}

/// De-serialization and subsequent decompression (10 bits) of a polynomial;
/// approximate inverse of poly_compress_d10. The coefficients of `r` are
/// unsigned canonical.
pub(crate) fn poly_decompress_d10(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D10]) {
    let ret = poly_decompress_d10_native(&mut r.coeffs, a);
    if ret == NativeResult::Success {
        assert_bound(&r.coeffs, 0, MLKEM_Q);
        return;
    }

    poly_decompress_d10_c(r, a);
}

pub(crate) fn poly_compress_d5_c(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D5], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);

    for i in 0..MLKEM_N / 8 {
        let mut t = [0u8; 8];
        for j in 0..8 {
            t[j] = scalar_compress_d5(a.coeffs[8 * i + j]);
        }

        r[i * 5] = t[0] | (t[1] << 5);
        r[i * 5 + 1] = (t[1] >> 3) | (t[2] << 2) | (t[3] << 7);
        r[i * 5 + 2] = (t[3] >> 1) | (t[4] << 4);
        r[i * 5 + 3] = (t[4] >> 4) | (t[5] << 1) | (t[6] << 6);
        r[i * 5 + 4] = (t[6] >> 2) | (t[7] << 3);
    }
}

/// Compression (5 bits) and subsequent serialization of a polynomial.
///
/// The coefficients of `a` must be unsigned canonical.
pub(crate) fn poly_compress_d5(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D5], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    let ret = poly_compress_d5_native(r, &a.coeffs);
    if ret == NativeResult::Success {
        return;
    }

    poly_compress_d5_c(r, a);
}

pub(crate) fn poly_compress_d11_c(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D11], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);

    for j in 0..MLKEM_N / 8 {
        let mut t = [0u16; 8];
        for k in 0..8 {
            t[k] = scalar_compress_d11(a.coeffs[8 * j + k]);
        }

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
    }
}

/// Compression (11 bits) and subsequent serialization of a polynomial.
///
/// The coefficients of `a` must be unsigned canonical.
pub(crate) fn poly_compress_d11(r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D11], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    let ret = poly_compress_d11_native(r, &a.coeffs);
    if ret == NativeResult::Success {
        return;
    }

    poly_compress_d11_c(r, a);
}

pub(crate) fn poly_decompress_d5_c(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D5]) {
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

        /* and copy to the correct slice in r[] */
        for j in 0..8 {
            r.coeffs[8 * i + j] = scalar_decompress_d5(t[j]);
        }
    }

    assert_bound(&r.coeffs, 0, MLKEM_Q);
}

/// De-serialization and subsequent decompression (5 bits) of a polynomial;
/// approximate inverse of poly_compress_d5. The coefficients of `r` are
/// unsigned canonical.
pub(crate) fn poly_decompress_d5(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D5]) {
    let ret = poly_decompress_d5_native(&mut r.coeffs, a);
    if ret == NativeResult::Success {
        assert_bound(&r.coeffs, 0, MLKEM_Q);
        return;
    }

    poly_decompress_d5_c(r, a);
}

pub(crate) fn poly_decompress_d11_c(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D11]) {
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

        for k in 0..8 {
            r.coeffs[8 * j + k] = scalar_decompress_d11(t[k]);
        }
    }

    assert_bound(&r.coeffs, 0, MLKEM_Q);
}

/// De-serialization and subsequent decompression (11 bits) of a polynomial;
/// approximate inverse of poly_compress_d11. The coefficients of `r` are
/// unsigned canonical.
pub(crate) fn poly_decompress_d11(r: &mut Poly, a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D11]) {
    let ret = poly_decompress_d11_native(&mut r.coeffs, a);
    if ret == NativeResult::Success {
        assert_bound(&r.coeffs, 0, MLKEM_Q);
        return;
    }

    poly_decompress_d11_c(r, a);
}

pub(crate) fn poly_tobytes_c(r: &mut [u8; MLKEM_POLYBYTES], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);

    for i in 0..MLKEM_N / 2 {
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
    }
}

/// Serialization of a polynomial.
///
/// The coefficients of `a` must be unsigned canonical.
pub(crate) fn poly_tobytes(r: &mut [u8; MLKEM_POLYBYTES], a: &Poly) {
    assert_bound(&a.coeffs, 0, MLKEM_Q);
    let ret = poly_tobytes_native(r, &a.coeffs);
    if ret == NativeResult::Success {
        return;
    }

    poly_tobytes_c(r, a);
}

pub(crate) fn poly_frombytes_c(r: &mut Poly, a: &[u8; MLKEM_POLYBYTES]) {
    for i in 0..MLKEM_N / 2 {
        let t0 = i16::from(a[3 * i]);
        let t1 = i16::from(a[3 * i + 1]);
        let t2 = i16::from(a[3 * i + 2]);
        r.coeffs[2 * i] = t0 | ((t1 << 8) & 0xFFF);
        r.coeffs[2 * i + 1] = (t1 >> 4) | (t2 << 4);
    }

    /* Note that the coefficients are not canonical */
    assert_bound(&r.coeffs, 0, MLKEM_UINT12_LIMIT);
}

/// De-serialization of a polynomial; inverse of poly_tobytes. The
/// coefficients of `r` are in 0 .. 4095.
pub(crate) fn poly_frombytes(r: &mut Poly, a: &[u8; MLKEM_POLYBYTES]) {
    let ret = poly_frombytes_native(&mut r.coeffs, a);
    if ret == NativeResult::Success {
        assert_bound(&r.coeffs, 0, MLKEM_UINT12_LIMIT);
        return;
    }

    poly_frombytes_c(r, a);
}

const _: () = assert!(
    MLKEM_INDCPA_MSGBYTES == MLKEM_N / 8,
    "MLKEM_INDCPA_MSGBYTES must be equal to MLKEM_N/8 bytes!"
);

/// Convert a 32-byte message to a polynomial.
pub(crate) fn poly_frommsg(r: &mut Poly, msg: &[u8; MLKEM_INDCPA_MSGBYTES]) {
    for i in 0..MLKEM_N / 8 {
        for j in 0..8 {
            /* ct_sel_int16(MLKEM_Q_HALF, 0, b) is `Decompress_1(b != 0)`
             * as per @[FIPS203, Eq (4.8)]. */

            /* Prevent the compiler from recognizing this as a bit selection */
            let mask = value_barrier_u8(1 << j);
            r.coeffs[8 * i + j] = ct_sel_int16(MLKEM_Q_HALF as i16, 0, u16::from(msg[i] & mask));
        }
    }
    assert_abs_bound(&r.coeffs, MLKEM_Q);
}

/// Convert a polynomial to a 32-byte message.
///
/// The coefficients of `r` must be unsigned canonical.
pub(crate) fn poly_tomsg(msg: &mut [u8; MLKEM_INDCPA_MSGBYTES], r: &Poly) {
    assert_bound(&r.coeffs, 0, MLKEM_Q);

    for i in 0..MLKEM_N / 8 {
        msg[i] = 0;
        for j in 0..8 {
            let t = scalar_compress_d1(r.coeffs[8 * i + j]);
            msg[i] |= t << j;
        }
    }
}
