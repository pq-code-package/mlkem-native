// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Operations on vectors of polynomials; mirrors `mlkem/src/poly_k.[ch]`,
//! which has the specification of every function. Compiled once per parameter
//! set.

use super::params_k::*;
use super::{
    poly_cbd_eta1, poly_compress_du, poly_decompress_du,
    polyvec_basemul_acc_montgomery_cached_k_native,
};
use crate::common::*;
use crate::compress::*;
use crate::debug::*;
use crate::native::*;
use crate::params::*;
use crate::poly::*;
use crate::sampling::poly_cbd2 as poly_cbd_eta2;
use crate::symmetric::*;
use crate::verify::*;

/// Vector of MLKEM_K polynomials.
#[repr(C, align(32))]
pub(crate) struct Polyvec {
    /// Component polynomials.
    pub(crate) vec: [Poly; MLKEM_K],
}

/// MLKEM_K x MLKEM_K matrix of polynomials.
#[repr(C, align(32))]
pub(crate) struct Polymat {
    /// Rows of the matrix.
    pub(crate) vec: [Polyvec; MLKEM_K],
}

/// Vector of MLKEM_K PolyMulcache entries.
#[repr(C, align(32))]
pub(crate) struct PolyvecMulcache {
    /// Per-component caches.
    pub(crate) vec: [PolyMulcache; MLKEM_K],
}

macro_rules! impl_zeroize {
    ($($type:ty),*) => {$(
        impl Zeroize for $type {
            const ZERO: Self = Self { vec: Zeroize::ZERO };

            #[inline(always)]
            fn zeroize(&mut self) {
                self.vec.zeroize();
            }
        }
    )*};
}
impl_zeroize!(Polyvec, Polymat, PolyvecMulcache);

/// Compress and serialize vector of polynomials.
///
/// The coefficients of `a` must be unsigned canonical.
pub(crate) fn polyvec_compress_du(r: &mut [u8; MLKEM_POLYVECCOMPRESSEDBYTES_DU], a: &Polyvec) {
    assert_bound_2d(&a.vec, 0, MLKEM_Q);

    for i in 0..MLKEM_K {
        poly_compress_du(r.chunk_mut(i), &a.vec[i]);
    }
}

/// De-serialize and decompress vector of polynomials; approximate inverse of
/// polyvec_compress_du. The coefficients of `r` are unsigned canonical.
pub(crate) fn polyvec_decompress_du(r: &mut Polyvec, a: &[u8; MLKEM_POLYVECCOMPRESSEDBYTES_DU]) {
    for i in 0..MLKEM_K {
        poly_decompress_du(&mut r.vec[i], a.chunk(i));
    }

    assert_bound_2d(&r.vec, 0, MLKEM_Q);
}

/// Serialize vector of polynomials.
///
/// The coefficients of `a` must be unsigned canonical.
pub(crate) fn polyvec_tobytes(r: &mut [u8; MLKEM_POLYVECBYTES], a: &Polyvec) {
    assert_bound_2d(&a.vec, 0, MLKEM_Q);

    for i in 0..MLKEM_K {
        poly_tobytes(r.chunk_mut(i), &a.vec[i]);
    }
}

/// De-serialize vector of polynomials; inverse of polyvec_tobytes. The
/// coefficients of `r` are in 0 .. 4095.
pub(crate) fn polyvec_frombytes(r: &mut Polyvec, a: &[u8; MLKEM_POLYVECBYTES]) {
    for i in 0..MLKEM_K {
        poly_frombytes(&mut r.vec[i], a.chunk(i));
    }

    assert_bound_2d(&r.vec, 0, MLKEM_UINT12_LIMIT);
}

/// Apply forward NTT to all elements of a vector of polynomials.
pub(crate) fn polyvec_ntt(r: &mut Polyvec) {
    for i in 0..MLKEM_K {
        poly_ntt(&mut r.vec[i]);
    }

    assert_abs_bound_2d(&r.vec, NTT_BOUND);
}

/// Apply inverse NTT to all elements of a vector of polynomials and multiply
/// by Montgomery factor 2^16.
pub(crate) fn polyvec_invntt_tomont(r: &mut Polyvec) {
    for i in 0..MLKEM_K {
        poly_invntt_tomont(&mut r.vec[i]);
    }

    assert_abs_bound_2d(&r.vec, INVNTT_BOUND);
}

pub(crate) fn polyvec_basemul_acc_montgomery_cached_c(
    r: &mut Poly,
    a: &Polyvec,
    b: &Polyvec,
    b_cache: &PolyvecMulcache,
) {
    assert_bound_2d(&a.vec, 0, MLKEM_UINT12_LIMIT);

    for i in 0..MLKEM_N / 2 {
        let mut t = [0i32; 2];
        for k in 0..MLKEM_K {
            let a0 = i32::from(a.vec[k].coeffs[2 * i]);
            let a1 = i32::from(a.vec[k].coeffs[2 * i + 1]);
            let b0 = i32::from(b.vec[k].coeffs[2 * i]);
            let b1 = i32::from(b.vec[k].coeffs[2 * i + 1]);
            t[0] += a1 * i32::from(b_cache.vec[k].coeffs[i]);
            t[0] += a0 * b0;
            t[1] += a0 * b1;
            t[1] += a1 * b0;
        }
        r.coeffs[2 * i] = montgomery_reduce(t[0]);
        r.coeffs[2 * i + 1] = montgomery_reduce(t[1]);
    }
}

/// Scalar product of two vectors of polynomials in NTT domain, using mulcache
/// for second operand.
///
/// The coefficients of `a` must be in 0 .. 4095. No bounds guarantees for the
/// coefficients of the result.
pub(crate) fn polyvec_basemul_acc_montgomery_cached(
    r: &mut Poly,
    a: &Polyvec,
    b: &Polyvec,
    b_cache: &PolyvecMulcache,
) {
    assert_bound_2d(&a.vec, 0, MLKEM_UINT12_LIMIT);
    let ret =
        polyvec_basemul_acc_montgomery_cached_k_native(&mut r.coeffs, &a.vec, &b.vec, &b_cache.vec);
    if ret == NativeResult::Success {
        return;
    }

    polyvec_basemul_acc_montgomery_cached_c(r, a, b, b_cache);
}

/// Computes the mulcache for a vector of polynomials in NTT domain.
pub(crate) fn polyvec_mulcache_compute(x: &mut PolyvecMulcache, a: &Polyvec) {
    for i in 0..MLKEM_K {
        poly_mulcache_compute(&mut x.vec[i], &a.vec[i]);
    }
}

/// Applies Barrett reduction to each coefficient of each element of a vector
/// of polynomials. The result is unsigned canonical.
pub(crate) fn polyvec_reduce(r: &mut Polyvec) {
    for i in 0..MLKEM_K {
        poly_reduce(&mut r.vec[i]);
    }

    assert_bound_2d(&r.vec, 0, MLKEM_Q);
}

/// Add vectors of polynomials.
pub(crate) fn polyvec_add(r: &mut Polyvec, b: &Polyvec) {
    for i in 0..MLKEM_K {
        poly_add(&mut r.vec[i], &b.vec[i]);
    }
}

/// In-place conversion of all coefficients of a polynomial vector from the
/// normal domain to the Montgomery domain.
pub(crate) fn polyvec_tomont(r: &mut Polyvec) {
    for i in 0..MLKEM_K {
        poly_tomont(&mut r.vec[i]);
    }

    assert_abs_bound_2d(&r.vec, MLKEM_Q);
}

/// Batch sample four polynomials deterministically from a seed and nonces,
/// with output polynomials close to centered binomial distribution with
/// parameter MLKEM_ETA1. The last output is optional.
#[allow(clippy::too_many_arguments)]
pub(crate) fn poly_getnoise_eta1_4x(
    r0: &mut Poly,
    r1: &mut Poly,
    r2: &mut Poly,
    r3: Option<&mut Poly>,
    seed: &[u8; MLKEM_SYMBYTES],
    nonce0: u8,
    nonce1: u8,
    nonce2: u8,
    nonce3: u8,
) -> Result<(), Error> {
    let mut buf = Alloc::<[[u8; MLKEM_ETA1 * MLKEM_N / 4]; 4]>::new();
    let mut extkey = Alloc::<[[u8; align_up(MLKEM_SYMBYTES + 1)]; 4]>::new();
    extkey[0][..MLKEM_SYMBYTES].copy_from_slice(seed);
    extkey[1][..MLKEM_SYMBYTES].copy_from_slice(seed);
    extkey[2][..MLKEM_SYMBYTES].copy_from_slice(seed);
    extkey[3][..MLKEM_SYMBYTES].copy_from_slice(seed);
    extkey[0][MLKEM_SYMBYTES] = nonce0;
    extkey[1][MLKEM_SYMBYTES] = nonce1;
    extkey[2][MLKEM_SYMBYTES] = nonce2;
    extkey[3][MLKEM_SYMBYTES] = nonce3;

    if !cfg!(mlkem_native_serial_fips202) {
        prf_eta_x4(&mut buf, &extkey)?;
    } else {
        prf_eta(&mut buf[0], extkey[0].chunk(0))?;
        prf_eta(&mut buf[1], extkey[1].chunk(0))?;
        prf_eta(&mut buf[2], extkey[2].chunk(0))?;
        if r3.is_some() {
            prf_eta(&mut buf[3], extkey[3].chunk(0))?;
        }
    }

    poly_cbd_eta1(r0, &buf[0]);
    poly_cbd_eta1(r1, &buf[1]);
    poly_cbd_eta1(r2, &buf[2]);
    if let Some(r3) = r3 {
        poly_cbd_eta1(r3, &buf[3]);
        assert_abs_bound(&r3.coeffs, MLKEM_ETA1 as i32 + 1);
    }

    assert_abs_bound(&r0.coeffs, MLKEM_ETA1 as i32 + 1);
    assert_abs_bound(&r1.coeffs, MLKEM_ETA1 as i32 + 1);
    assert_abs_bound(&r2.coeffs, MLKEM_ETA1 as i32 + 1);

    Ok(())
}

/* If MLKEM_ETA1 == MLKEM_ETA2, one function serves both. */
pub(crate) use poly_getnoise_eta1_4x as poly_getnoise_eta2_4x;

/// Sample a polynomial deterministically from a seed and a nonce, with output
/// polynomial close to centered binomial distribution with parameter
/// MLKEM_ETA2.
pub(crate) fn poly_getnoise_eta2(
    r: &mut Poly,
    seed: &[u8; MLKEM_SYMBYTES],
    nonce: u8,
) -> Result<(), Error> {
    let mut buf = Alloc::<[u8; MLKEM_ETA2 * MLKEM_N / 4]>::new();
    let mut extkey = Alloc::<[u8; MLKEM_SYMBYTES + 1]>::new();

    extkey[..MLKEM_SYMBYTES].copy_from_slice(seed);
    extkey[MLKEM_SYMBYTES] = nonce;
    prf_eta(&mut *buf, &extkey)?;

    poly_cbd_eta2(r, &buf);

    assert_abs_bound(&r.coeffs, MLKEM_ETA2 as i32 + 1);

    Ok(())
}

/// Batch sample four polynomials deterministically from a seed and nonces,
/// with output polynomials close to centered binomial distribution with
/// parameter MLKEM_ETA1 for the first two, and MLKEM_ETA2 for the last two.
/// Only used for ML-KEM-512.
#[allow(clippy::too_many_arguments)]
pub(crate) fn poly_getnoise_eta1122_4x(
    r0: &mut Poly,
    r1: &mut Poly,
    r2: &mut Poly,
    r3: &mut Poly,
    seed: &[u8; MLKEM_SYMBYTES],
    nonce0: u8,
    nonce1: u8,
    nonce2: u8,
    nonce3: u8,
) -> Result<(), Error> {
    let mut buf = Alloc::<[[u8; MLKEM_ETA1 * MLKEM_N / 4]; 4]>::new();
    let mut extkey = Alloc::<[[u8; align_up(MLKEM_SYMBYTES + 1)]; 4]>::new();

    extkey[0][..MLKEM_SYMBYTES].copy_from_slice(seed);
    extkey[1][..MLKEM_SYMBYTES].copy_from_slice(seed);
    extkey[2][..MLKEM_SYMBYTES].copy_from_slice(seed);
    extkey[3][..MLKEM_SYMBYTES].copy_from_slice(seed);
    extkey[0][MLKEM_SYMBYTES] = nonce0;
    extkey[1][MLKEM_SYMBYTES] = nonce1;
    extkey[2][MLKEM_SYMBYTES] = nonce2;
    extkey[3][MLKEM_SYMBYTES] = nonce3;

    /* On systems with fast batched Keccak, we use 4-fold batched PRF,
     * even though that means generating more random data in buf[2] and buf[3]
     * than necessary. */
    if !cfg!(mlkem_native_serial_fips202) {
        prf_eta_x4(&mut buf, &extkey)?;
    } else {
        prf_eta(&mut buf[0], extkey[0].chunk(0))?;
        prf_eta(&mut buf[1], extkey[1].chunk(0))?;
        prf_eta(&mut buf[2][..MLKEM_ETA2 * MLKEM_N / 4], extkey[2].chunk(0))?;
        prf_eta(&mut buf[3][..MLKEM_ETA2 * MLKEM_N / 4], extkey[3].chunk(0))?;
    }

    poly_cbd_eta1(r0, &buf[0]);
    poly_cbd_eta1(r1, &buf[1]);
    poly_cbd_eta2(r2, buf[2].chunk(0));
    poly_cbd_eta2(r3, buf[3].chunk(0));

    assert_abs_bound(&r0.coeffs, MLKEM_ETA1 as i32 + 1);
    assert_abs_bound(&r1.coeffs, MLKEM_ETA1 as i32 + 1);
    assert_abs_bound(&r2.coeffs, MLKEM_ETA2 as i32 + 1);
    assert_abs_bound(&r3.coeffs, MLKEM_ETA2 as i32 + 1);

    Ok(())
}
