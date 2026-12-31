// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Rejection sampling and sampling from the centered binomial distribution;
//! mirrors `mlkem/src/sampling.[ch]`, which has the specification of every
//! function.

use crate::common::*;
use crate::debug::*;
use crate::native::*;
use crate::params::*;
use crate::poly::*;
use crate::symmetric::*;
use crate::verify::*;

pub(crate) fn rej_uniform_c(
    r: &mut [i16; MLKEM_N],
    target: usize,
    offset: usize,
    buf: &[u8],
) -> usize {
    assert_bound(&r[..offset], 0, MLKEM_Q);

    let mut ctr = offset;
    let mut pos = 0;
    while ctr < target && pos + 3 <= buf.len() {
        let val0 = ((u16::from(buf[pos]) | (u16::from(buf[pos + 1]) << 8)) & 0xFFF) as i16;
        let val1 =
            (((u16::from(buf[pos + 1]) >> 4) | (u16::from(buf[pos + 2]) << 4)) & 0xFFF) as i16;
        pos += 3;

        if i32::from(val0) < MLKEM_Q {
            r[ctr] = val0;
            ctr += 1;
        }
        if ctr < target && i32::from(val1) < MLKEM_Q {
            r[ctr] = val1;
            ctr += 1;
        }
    }

    assert_bound(&r[..ctr], 0, MLKEM_Q);
    ctr
}

/// Run rejection sampling on uniform random bytes to generate uniform random
/// integers mod MLKEM_Q.
///
/// `offset` is the number of coefficients that have already been sampled.
/// Returns the new offset, at most `target`. If it is less than `target`,
/// the entire input buffer has been consumed.
fn rej_uniform(r: &mut [i16; MLKEM_N], target: usize, offset: usize, buf: &[u8]) -> usize {
    if offset == 0 {
        if let Some(res) = rej_uniform_native(r, target, buf) {
            assert_bound(&r[..res], 0, MLKEM_Q);
            return res;
        }
    }

    rej_uniform_c(r, target, offset, buf)
}

const MLKEM_GEN_MATRIX_NBLOCKS: usize =
    (12 * MLKEM_N / 8 * (1 << 12) / MLKEM_Q as usize + XOF_RATE) / XOF_RATE;

/// Generate four polynomials using rejection sampling on (pseudo-)uniformly
/// random bytes sampled from a seed.
pub(crate) fn poly_rej_uniform_x4(
    vec0: &mut Poly,
    vec1: &mut Poly,
    vec2: &mut Poly,
    vec3: &mut Poly,
    seed: &[[u8; align_up(MLKEM_SYMBYTES + 2)]; 4],
) -> Result<(), Error> {
    /* Temporary buffers for XOF output before rejection sampling */
    let mut buf = Alloc::<[[u8; align_up(MLKEM_GEN_MATRIX_NBLOCKS * XOF_RATE)]; 4]>::new();

    /* Tracks the number of coefficients we have already sampled */
    let mut ctr = [0; 4];
    let mut statex = XofX4Ctx::new();

    xof_x4_absorb(&mut statex, seed, MLKEM_SYMBYTES + 2)?;

    /*
     * Initially, squeeze heuristic number of MLKEM_GEN_MATRIX_NBLOCKS.
     * This should generate the matrix entries with high probability.
     */
    xof_x4_squeezeblocks(&mut buf, MLKEM_GEN_MATRIX_NBLOCKS, &mut statex)?;
    let mut buflen = MLKEM_GEN_MATRIX_NBLOCKS * XOF_RATE;
    ctr[0] = rej_uniform(&mut vec0.coeffs, MLKEM_N, 0, &buf[0][..buflen]);
    ctr[1] = rej_uniform(&mut vec1.coeffs, MLKEM_N, 0, &buf[1][..buflen]);
    ctr[2] = rej_uniform(&mut vec2.coeffs, MLKEM_N, 0, &buf[2][..buflen]);
    ctr[3] = rej_uniform(&mut vec3.coeffs, MLKEM_N, 0, &buf[3][..buflen]);

    /*
     * So long as not all matrix entries have been generated, squeeze
     * one more block a time until we're done.
     */
    buflen = XOF_RATE;
    while ctr[0] < MLKEM_N || ctr[1] < MLKEM_N || ctr[2] < MLKEM_N || ctr[3] < MLKEM_N {
        xof_x4_squeezeblocks(&mut buf, 1, &mut statex)?;
        ctr[0] = rej_uniform(&mut vec0.coeffs, MLKEM_N, ctr[0], &buf[0][..buflen]);
        ctr[1] = rej_uniform(&mut vec1.coeffs, MLKEM_N, ctr[1], &buf[1][..buflen]);
        ctr[2] = rej_uniform(&mut vec2.coeffs, MLKEM_N, ctr[2], &buf[2][..buflen]);
        ctr[3] = rej_uniform(&mut vec3.coeffs, MLKEM_N, ctr[3], &buf[3][..buflen]);
    }

    Ok(())
}

/// Generate polynomial using rejection sampling on (pseudo-)uniformly random
/// bytes sampled from a seed.
pub(crate) fn poly_rej_uniform(
    entry: &mut Poly,
    seed: &[u8; MLKEM_SYMBYTES + 2],
) -> Result<(), Error> {
    let mut state = XofCtx::new();
    let mut buf = Alloc::<[u8; MLKEM_GEN_MATRIX_NBLOCKS * XOF_RATE]>::new();

    xof_absorb(&mut state, seed)?;

    /* Initially, squeeze + sample heuristic number of MLKEM_GEN_MATRIX_NBLOCKS.
     */
    /* This should generate the matrix entry with high probability. */
    xof_squeezeblocks(&mut *buf, &mut state)?;
    let mut buflen = MLKEM_GEN_MATRIX_NBLOCKS * XOF_RATE;
    let mut ctr = rej_uniform(&mut entry.coeffs, MLKEM_N, 0, &buf[..buflen]);

    /* Squeeze + sample one more block a time until we're done */
    buflen = XOF_RATE;
    while ctr < MLKEM_N {
        xof_squeezeblocks(&mut buf[..buflen], &mut state)?;
        ctr = rej_uniform(&mut entry.coeffs, MLKEM_N, ctr, &buf[..buflen]);
    }

    Ok(())
}

/// Load 4 bytes into a 32-bit integer in little-endian order.
#[inline]
fn load32_littleendian(x: &[u8; 4]) -> u32 {
    let mut r = u32::from(x[0]);
    r |= u32::from(x[1]) << 8;
    r |= u32::from(x[2]) << 16;
    r |= u32::from(x[3]) << 24;
    r
}

/// Given an array of uniformly random bytes, compute a polynomial with
/// coefficients distributed according to a centered binomial distribution
/// with parameter eta=2.
pub(crate) fn poly_cbd2(r: &mut Poly, buf: &[u8; 2 * MLKEM_N / 4]) {
    for i in 0..MLKEM_N / 8 {
        let t = load32_littleendian(buf.chunk(i));
        let mut d = t & 0x55555555;
        d += (t >> 1) & 0x55555555;

        for j in 0..8 {
            let a = ((d >> (4 * j)) & 0x3) as i16;
            let b = ((d >> (4 * j + 2)) & 0x3) as i16;
            r.coeffs[8 * i + j] = a - b;
        }
    }
}

/// Load 3 bytes into a 32-bit integer in little-endian order. This function is
/// only needed for ML-KEM-512.
#[inline]
fn load24_littleendian(x: &[u8; 3]) -> u32 {
    let mut r = u32::from(x[0]);
    r |= u32::from(x[1]) << 8;
    r |= u32::from(x[2]) << 16;
    r
}

/// Given an array of uniformly random bytes, compute a polynomial with
/// coefficients distributed according to a centered binomial distribution
/// with parameter eta=3. This function is only needed for ML-KEM-512.
pub(crate) fn poly_cbd3(r: &mut Poly, buf: &[u8; 3 * MLKEM_N / 4]) {
    for i in 0..MLKEM_N / 4 {
        let t = load24_littleendian(buf.chunk(i));
        let mut d = t & 0x00249249;
        d += (t >> 1) & 0x00249249;
        d += (t >> 2) & 0x00249249;

        for j in 0..4 {
            let a = ((d >> (6 * j)) & 0x7) as i16;
            let b = ((d >> (6 * j + 3)) & 0x7) as i16;
            r.coeffs[4 * i + j] = a - b;
        }
    }
}
