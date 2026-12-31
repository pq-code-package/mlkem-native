// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Arithmetic on polynomials; mirrors `mlkem/src/poly.[ch]`, which has the
//! specification of every function and the reasoning behind its bounds.

use crate::debug::*;
use crate::native::*;
use crate::params::*;
use crate::verify::*;
use crate::zetas::ZETAS;

/// Absolute exclusive upper bound for the output of the inverse NTT
pub(crate) const INVNTT_BOUND: i32 = 8 * MLKEM_Q;

/// Absolute exclusive upper bound for the output of the forward NTT
pub(crate) const NTT_BOUND: i32 = 8 * MLKEM_Q;

/// Element of R_q = Z_q\[X\]/(X^n + 1). Represents polynomial
/// coeffs\[0\] + X*coeffs\[1\] + X^2*coeffs\[2\] + ... + X^{n-1}*coeffs\[n-1\].
#[repr(C, align(32))]
pub(crate) struct Poly {
    /// Polynomial coefficients.
    pub(crate) coeffs: [i16; MLKEM_N],
}

/// INTERNAL representation of precomputed data speeding up
/// the base multiplication of two polynomials in NTT domain.
#[repr(C, align(32))]
pub(crate) struct PolyMulcache {
    /// Cached coefficients.
    pub(crate) coeffs: [i16; MLKEM_N >> 1],
}

impl Zeroize for Poly {
    const ZERO: Self = Self {
        coeffs: Zeroize::ZERO,
    };

    #[inline(always)]
    fn zeroize(&mut self) {
        self.coeffs.zeroize();
    }
}

impl Zeroize for PolyMulcache {
    const ZERO: Self = Self {
        coeffs: Zeroize::ZERO,
    };

    #[inline(always)]
    fn zeroize(&mut self) {
        self.coeffs.zeroize();
    }
}

/// Generic Montgomery reduction; given a 32-bit integer a, computes a 16-bit
/// integer congruent to a * R^-1 mod MLKEM_Q, where R=2^16.
///
/// The absolute value of `a` must be smaller than
/// `i32::MAX - 2^15 * MLKEM_Q`. The absolute value of the result is
/// at most ceil(|a| / 2^16) + (MLKEM_Q + 1)/2.
#[inline(always)]
pub(crate) fn montgomery_reduce(a: i32) -> i16 {
    /* check-magic: 62209 == unsigned_mod(pow(MLKEM_Q, -1, 2^16), 2^16) */
    const QINV: u32 = 62209;

    /* Compute a*q^{-1} mod 2^16 in unsigned representatives. */
    let a_reduced = a as u16;
    let a_inverted = (u32::from(a_reduced) * QINV) as u16;

    /* Lift to signed canonical representative mod 2^16. */
    let t = a_inverted as i16;

    debug_assert!(
        a < (i32::MAX - ((1 << 15) * MLKEM_Q)) && a > -(i32::MAX - ((1 << 15) * MLKEM_Q))
    );

    let mut r = a - (i32::from(t) * MLKEM_Q);

    r >>= 16;
    /* Bounds: |r >> 16| <= ceil(|r| / 2^16)
     *                   <= ceil(|a| / 2^16 + MLKEM_Q / 2)
     *                   <= ceil(|a| / 2^16) + (MLKEM_Q + 1) / 2
     *
     * (Note that |a >> n| = ceil(|a| / 2^16) for negative a)
     */
    r as i16
}

/// Montgomery multiplication modulo MLKEM_Q.
///
/// `b` must be signed canonical (abs value < (MLKEM_Q+1)/2). The result is
/// smaller than MLKEM_Q in absolute value.
#[inline]
fn fqmul(a: i16, b: i16) -> i16 {
    assert_abs_bound(&[b], MLKEM_Q_HALF);

    let res = montgomery_reduce(i32::from(a) * i32::from(b));
    /* Bounds:
     * |res| <= ceil(|a| * |b| / 2^16) + (MLKEM_Q + 1) / 2
     *       <= ceil(2^15 * ((MLKEM_Q - 1)/2) / 2^16) + (MLKEM_Q + 1) / 2
     *       <= ceil((MLKEM_Q - 1) / 4) + (MLKEM_Q + 1) / 2
     *        < MLKEM_Q
     */

    assert_abs_bound(&[res], MLKEM_Q);
    res
}

/// Barrett reduction; given a 16-bit integer a, computes the centered
/// representative congruent to a mod MLKEM_Q in
/// \[-(MLKEM_Q-1)/2, (MLKEM_Q-1)/2\].
#[inline]
fn barrett_reduce(a: i16) -> i16 {
    /* Barrett reduction approximates
     * ```
     *     round(a/MLKEM_Q)
     *   = round(a*(2^N/MLKEM_Q))/2^N)
     *  ~= round(a*round(2^N/MLKEM_Q)/2^N)
     * ```
     * Here, we pick N=26.
     */
    const MAGIC: i32 = 20159; /* check-magic: 20159 == round(2^26 / MLKEM_Q) */

    let t = (MAGIC * i32::from(a) + (1 << 25)) >> 26;

    /*
     * t is in -10 .. +10, so we need 32-bit math to
     * evaluate t * MLKEM_Q and the subsequent subtraction
     */
    let res = (i32::from(a) - t * MLKEM_Q) as i16;

    assert_abs_bound(&[res], MLKEM_Q_HALF);
    res
}

pub(crate) fn poly_tomont_c(r: &mut Poly) {
    const F: i16 = 1353; /* check-magic: 1353 == signed_mod(2^32, MLKEM_Q) */
    for i in 0..MLKEM_N {
        r.coeffs[i] = fqmul(r.coeffs[i], F);
    }

    assert_abs_bound(&r.coeffs, MLKEM_Q);
}

/// In-place conversion of all coefficients of a polynomial from the normal
/// domain to the Montgomery domain.
///
/// Bounds: output < MLKEM_Q in absolute value.
pub(crate) fn poly_tomont(r: &mut Poly) {
    let ret = poly_tomont_native(&mut r.coeffs);
    if ret == NativeResult::Success {
        assert_abs_bound(&r.coeffs, MLKEM_Q);
        return;
    }

    poly_tomont_c(r);
}

/// Constant-time conversion of signed representatives modulo MLKEM_Q within
/// range \[-(MLKEM_Q-1), MLKEM_Q-1\] into unsigned representatives within
/// range \[0, MLKEM_Q-1\].
#[inline]
fn scalar_signed_to_unsigned_q(mut c: i16) -> i16 {
    assert_abs_bound(&[c], MLKEM_Q);

    /* Add MLKEM_Q if c is negative, but in constant time.
     *
     * Note that c + MLKEM_Q does not overflow in i16. */
    c = ct_sel_int16(c + MLKEM_Q as i16, c, ct_cmask_neg_i16(c));

    assert_bound(&[c], 0, MLKEM_Q);
    c
}

pub(crate) fn poly_reduce_c(r: &mut Poly) {
    for i in 0..MLKEM_N {
        /* Barrett reduction, giving signed canonical representative */
        let t = barrett_reduce(r.coeffs[i]);
        /* Conditional addition to get unsigned canonical representative */
        r.coeffs[i] = scalar_signed_to_unsigned_q(t);
    }

    assert_bound(&r.coeffs, 0, MLKEM_Q);
}

/// Convert a polynomial to unsigned canonical representatives.
///
/// The input coefficients can be arbitrary integers in i16. The output
/// coefficients are in \[0,1,..,MLKEM_Q-1\].
pub(crate) fn poly_reduce(r: &mut Poly) {
    let ret = poly_reduce_native(&mut r.coeffs);
    if ret == NativeResult::Success {
        assert_bound(&r.coeffs, 0, MLKEM_Q);
        return;
    }

    poly_reduce_c(r);
}

/// Add two polynomials in place.
///
/// The coefficients of `r` and `b` must be such that the addition does not
/// overflow.
pub(crate) fn poly_add(r: &mut Poly, b: &Poly) {
    for i in 0..MLKEM_N {
        /* The preconditions imply that the addition stays within i16. */
        r.coeffs[i] += b.coeffs[i];
    }
}

/// Subtract two polynomials; no modular reduction is performed.
///
/// The coefficients of `r` and `b` must be such that the subtraction does not
/// overflow.
pub(crate) fn poly_sub(r: &mut Poly, b: &Poly) {
    for i in 0..MLKEM_N {
        /* The preconditions imply that the subtraction stays within i16. */
        r.coeffs[i] -= b.coeffs[i];
    }
}

pub(crate) fn poly_mulcache_compute_c(x: &mut PolyMulcache, a: &Poly) {
    for i in 0..MLKEM_N / 4 {
        x.coeffs[2 * i] = fqmul(a.coeffs[4 * i + 1], ZETAS[64 + i]);
        /* The values in zeta table are <= MLKEM_Q in absolute value,
         * so the negation in i16 is safe. */
        x.coeffs[2 * i + 1] = fqmul(a.coeffs[4 * i + 3], -ZETAS[64 + i]);
    }

    /*
     * This bound is true for the portable implementation, but not needed
     * in the higher level bounds reasoning. It is thus omitted
     * from the spec to not unnecessarily constrain native
     * implementations, but checked here nonetheless.
     */
    assert_abs_bound(&x.coeffs, MLKEM_Q);
}

/// Compute the mulcache for a polynomial in NTT domain.
///
/// The mulcache of a degree-2 polynomial b := b0 + b1*X in Fq\[X\]/(X^2-zeta)
/// is the value b1*zeta, needed when computing products of b in
/// Fq\[X\]/(X^2-zeta).
pub(crate) fn poly_mulcache_compute(x: &mut PolyMulcache, a: &Poly) {
    let ret = poly_mulcache_compute_native(&mut x.coeffs, &a.coeffs);
    if ret == NativeResult::Success {
        return;
    }

    poly_mulcache_compute_c(x, a);
}

/// Computes a block CT butterflies with a fixed twiddle factor,
/// using Montgomery multiplication.
/// Parameters:
/// - r: Base of polynomial (_not_ the base of butterfly block)
/// - zeta: Twiddle factor to use for the butterfly. This must be in
///   Montgomery form and signed canonical.
/// - start: Offset to the beginning of the butterfly block
/// - len: Index difference between coefficients subject to a butterfly
/// - bound: Ghost variable describing coefficient bound: Prior to `start`,
///   coefficients must be bound by `bound + MLKEM_Q`. Post `start`,
///   they must be bound by `bound`.
///
/// When this function returns, output coefficients in the index range
/// [start, start+2*len) have bound bumped to `bound + MLKEM_Q`.
#[inline(always)]
fn ntt_butterfly_block(r: &mut [i16; MLKEM_N], zeta: i16, start: usize, len: usize, bound: i32) {
    assert_abs_bound(&r[..start], bound + MLKEM_Q);
    assert_abs_bound(&r[start..], bound);
    /* With this, the compiler omits the bounds checks in the loop. */
    assert!(start + 2 * len <= MLKEM_N);
    for j in start..start + len {
        let t = fqmul(r[j + len], zeta);
        /* The precondition implies that the arithmetic does not overflow. */
        r[j + len] = r[j] - t;
        r[j] += t;
    }
}

/// Compute one layer of forward NTT
/// Parameters:
/// - r: Base of polynomial
/// - layer: Variable indicating which layer is being applied.
#[inline(always)]
fn ntt_layer(r: &mut [i16; MLKEM_N], layer: u32) {
    /* Twiddle factors for layer n are at indices 2^(n-1)..2^n-1. */
    let mut k = 1 << (layer - 1);
    let len = MLKEM_N >> layer;
    let mut start = 0;
    while start < MLKEM_N {
        let zeta = ZETAS[k];
        k += 1;
        ntt_butterfly_block(r, zeta, start, len, layer as i32 * MLKEM_Q);
        start += 2 * len;
    }
}

/*
 * Compute full forward NTT
 * NOTE: This particular implementation satisfies a much tighter
 * bound on the output coefficients (5*q) than the contractual one (8*q),
 * but this is not needed in the calling code. Should we change the
 * base multiplication strategy to require smaller NTT output bounds,
 * the proof may need strengthening.
 */
pub(crate) fn poly_ntt_c(p: &mut Poly) {
    assert_abs_bound(&p.coeffs, MLKEM_Q);

    let r = &mut p.coeffs;

    for layer in 1..=7 {
        ntt_layer(r, layer);
    }

    /* Check the stronger bound */
    assert_abs_bound(&p.coeffs, NTT_BOUND);
}

/// Compute the negacyclic number-theoretic transform (NTT) of a polynomial
/// in place.
///
/// The input is assumed to be in normal order and coefficient-wise bound by
/// MLKEM_Q in absolute value.
///
/// The output polynomial is in bitreversed order, or of a custom order if
/// USE_NATIVE_NTT_CUSTOM_ORDER is set, and coefficient-wise bound
/// by NTT_BOUND in absolute value.
pub(crate) fn poly_ntt(r: &mut Poly) {
    assert_abs_bound(&r.coeffs, MLKEM_Q);
    let ret = ntt_native(&mut r.coeffs);
    if ret == NativeResult::Success {
        assert_abs_bound(&r.coeffs, NTT_BOUND);
        return;
    }

    poly_ntt_c(r);
}

/// Compute one layer of inverse NTT
#[inline(always)]
fn invntt_layer(r: &mut [i16; MLKEM_N], layer: u32) {
    let len = MLKEM_N >> layer;
    let mut k = (1 << layer) - 1;
    let mut start = 0;
    while start < MLKEM_N {
        let zeta = ZETAS[k];
        k -= 1;
        /* With this, the compiler omits the bounds checks in the loop. */
        assert!(start + 2 * len <= MLKEM_N);
        for j in start..start + len {
            let t = r[j];
            /* The preconditions imply that the arithmetic does not overflow. */
            r[j] = barrett_reduce(t + r[j + len]);
            r[j + len] -= t;
            r[j + len] = fqmul(r[j + len], zeta);
        }
        start += 2 * len;
    }
}

pub(crate) fn poly_invntt_tomont_c(p: &mut Poly) {
    const F: i16 = 1441; /* check-magic: 1441 == pow(2,32 - 7,MLKEM_Q) */
    let r = &mut p.coeffs;

    /*
     * Scale input polynomial to account for Montgomery factor
     * and NTT twist. This also brings coefficients down to
     * absolute value < MLKEM_Q.
     */
    for j in 0..MLKEM_N {
        r[j] = fqmul(r[j], F);
    }

    /* Run the invNTT layers */
    for layer in (1..=7).rev() {
        invntt_layer(r, layer);
    }

    assert_abs_bound(&p.coeffs, INVNTT_BOUND);
}

/// Compute the inverse negacyclic number-theoretic transform (NTT) of a
/// polynomial in place; input assumed to be in bitreversed order, output in
/// normal order.
///
/// The input is assumed to be in bitreversed order, or of a custom order if
/// USE_NATIVE_NTT_CUSTOM_ORDER is set, and can have arbitrary
/// coefficients in i16.
///
/// The output polynomial is in normal order, and coefficient-wise bound by
/// INVNTT_BOUND in absolute value.
pub(crate) fn poly_invntt_tomont(r: &mut Poly) {
    let ret = intt_native(&mut r.coeffs);
    if ret == NativeResult::Success {
        assert_abs_bound(&r.coeffs, INVNTT_BOUND);
        return;
    }

    poly_invntt_tomont_c(r);
}
