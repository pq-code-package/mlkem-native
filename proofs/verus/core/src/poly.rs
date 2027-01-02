// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Arithmetic on polynomials; mirrors `mlkem/src/poly.[ch]`, which has the
//! specification of every function and the reasoning behind its bounds.

use crate::debug::*;
use crate::native::*;
use crate::params::*;
use crate::verify::*;
use crate::zetas::ZETAS;
#[cfg(verus_only)]
use crate::{
    assumptions::backend,
    lemmas::{
        bounds::*, montgomery::*, mulcache::*, ntt::*, ntt_order::*, poly::*, polynomial::*,
        words::*, zetas::*,
    },
    specs::{algebra::*, fips203::ntt::NTT},
};
#[cfg(verus_only)]
use vstd::prelude::*;

/// Absolute exclusive upper bound for the output of the inverse NTT
#[verus_verify]
pub(crate) const INVNTT_BOUND: i32 = 8 * MLKEM_Q;

/// Absolute exclusive upper bound for the output of the forward NTT
#[verus_verify]
pub(crate) const NTT_BOUND: i32 = 8 * MLKEM_Q;

/// Element of R_q = Z_q\[X\]/(X^n + 1). Represents polynomial
/// coeffs\[0\] + X*coeffs\[1\] + X^2*coeffs\[2\] + ... + X^{n-1}*coeffs\[n-1\].
#[verus_verify]
#[repr(C, align(32))]
pub(crate) struct Poly {
    /// Polynomial coefficients.
    pub(crate) coeffs: [i16; MLKEM_N],
}

/// INTERNAL representation of precomputed data speeding up
/// the base multiplication of two polynomials in NTT domain.
#[verus_verify]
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
#[verus_spec(result =>
    requires
        -(2147483647int - 32768 * 3329) < a < 2147483647int - 32768 * 3329,
    ensures
        zq(result as int) == montgomery_decode(a as int),
        -54525952 <= a <= 54525952 ==> -3329 < result < 3329,
)]
pub(crate) fn montgomery_reduce(a: i32) -> i16 {
    /* check-magic: 62209 == unsigned_mod(pow(MLKEM_Q, -1, 2^16), 2^16) */
    const QINV: u32 = 62209;

    /* Compute a*q^{-1} mod 2^16 in unsigned representatives. */
    let a_reduced = a as u16;
    proof! {
        assert(a_reduced as u32 * 62209 <= u32::MAX) by (nonlinear_arith)
            requires a_reduced <= 65535;
    }
    let a_inverted = (u32::from(a_reduced) * QINV) as u16;

    /* Lift to signed canonical representative mod 2^16. */
    let t = a_inverted as i16;

    proof! {
        assert((1i32 << 15) == 32768) by (bit_vector);
        assert(-32768 <= t <= 32767);
    }
    debug_assert!(
        a < (i32::MAX - ((1 << 15) * MLKEM_Q)) && a > -(i32::MAX - ((1 << 15) * MLKEM_Q))
    );

    let mut r = a - (i32::from(t) * MLKEM_Q);

    proof_decl! { let ghost numerator = r; }
    proof! { montgomery_numerator(a, a_reduced, a_inverted, t, numerator); }
    r >>= 16;
    proof! {
        assert(r == numerator >> 16);
        exact_arithmetic_shift(numerator, r);
        montgomery_reduction_refines(a as int, r as int, t as int);
    }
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
#[verus_spec(result =>
    requires
        -1665 < b < 1665,
    ensures
        zq(result as int) == zq_mul(zq(a as int), montgomery_decode(b as int)),
        -3329 < result < 3329,
)]
fn fqmul(a: i16, b: i16) -> i16 {
    assert_abs_bound(&[b], MLKEM_Q_HALF);

    proof! {
        signed_product_bound(a as int, b as int, 32768, 1664);
    }
    let res = montgomery_reduce(i32::from(a) * i32::from(b));
    proof! {
        montgomery_decode_product(a as int, b as int);
    }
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
#[verus_spec(result =>
    ensures
        zq(result as int) == zq(a as int),
        -1665 < result < 1665,
)]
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

    proof! {
        signed_product_bound(20159, a as int, 20159, 32768);
        assert((1i32 << 25) == 33554432) by (bit_vector);
    }
    let t = (MAGIC * i32::from(a) + (1 << 25)) >> 26;

    /*
     * t is in -10 .. +10, so we need 32-bit math to
     * evaluate t * MLKEM_Q and the subsequent subtraction
     */
    proof! { barrett_quotient(a, t); }
    let res = (i32::from(a) - t * MLKEM_Q) as i16;

    assert_abs_bound(&[res], MLKEM_Q_HALF);
    res
}

#[verus_spec(
    ensures
        polynomial_from_i16(final(r).coeffs@)
            == polynomial_to_montgomery(polynomial_from_i16(old(r).coeffs@)),
        seq_abs_bound(final(r).coeffs@, 0, 256, 3329),
)]
pub(crate) fn poly_tomont_c(r: &mut Poly) {
    const F: i16 = 1353; /* check-magic: 1353 == signed_mod(2^32, MLKEM_Q) */
    #[verus_spec(
        invariant
            F == 1353,
            forall|j: int| i <= j < 256 ==> #[trigger] r.coeffs@[j] == old(r).coeffs@[j],
            forall|j: int| 0 <= j < i ==> {
                &&& zq(#[trigger] r.coeffs@[j] as int) == zq_mul(
                    zq(old(r).coeffs@[j] as int),
                    montgomery_decode(1353),
                )
                &&& -3329 < r.coeffs@[j] < 3329
            },
    )]
    for i in 0..MLKEM_N {
        r.coeffs[i] = fqmul(r.coeffs[i], F);
    }
    proof! {
        assert(montgomery_decode(1353) == zq(montgomery_radix())) by (compute);
        tomont_refines(old(r).coeffs@, r.coeffs@);
    }

    assert_abs_bound(&r.coeffs, MLKEM_Q);
}

/// In-place conversion of all coefficients of a polynomial from the normal
/// domain to the Montgomery domain.
///
/// Bounds: output < MLKEM_Q in absolute value.
#[verus_spec(
    ensures
        polynomial_from_i16(final(r).coeffs@)
            == polynomial_to_montgomery(polynomial_from_i16(old(r).coeffs@)),
        seq_abs_bound(final(r).coeffs@, 0, 256, 3329),
)]
pub(crate) fn poly_tomont(r: &mut Poly) {
    let ret = poly_tomont_native(&mut r.coeffs);
    if ret == NativeResult::Success {
        proof! { tomont_native_refines(old(r).coeffs@, r.coeffs@); }
        assert_abs_bound(&r.coeffs, MLKEM_Q);
        return;
    }

    poly_tomont_c(r);
}

/// Constant-time conversion of signed representatives modulo MLKEM_Q within
/// range \[-(MLKEM_Q-1), MLKEM_Q-1\] into unsigned representatives within
/// range \[0, MLKEM_Q-1\].
#[inline]
#[verus_spec(result =>
    requires
        -3329 < c < 3329,
    ensures
        result == if c < 0 { c + 3329 } else { c as int },
)]
fn scalar_signed_to_unsigned_q(mut c: i16) -> i16 {
    assert_abs_bound(&[c], MLKEM_Q);

    /* Add MLKEM_Q if c is negative, but in constant time.
     *
     * Note that c + MLKEM_Q does not overflow in i16. */
    c = ct_sel_int16(c + MLKEM_Q as i16, c, ct_cmask_neg_i16(c));

    assert_bound(&[c], 0, MLKEM_Q);
    c
}

#[verus_spec(
    ensures
        polynomial_from_i16(final(r).coeffs@) == polynomial_from_i16(old(r).coeffs@),
        forall|i: int| 0 <= i < 256 ==> 0 <= #[trigger] final(r).coeffs@[i] < 3329,
)]
pub(crate) fn poly_reduce_c(r: &mut Poly) {
    #[verus_spec(
        invariant
            forall|j: int| i <= j < 256 ==> #[trigger] r.coeffs@[j] == old(r).coeffs@[j],
            forall|j: int| 0 <= j < i ==> {
                &&& zq(#[trigger] r.coeffs@[j] as int) == zq(old(r).coeffs@[j] as int)
                &&& 0 <= r.coeffs@[j] < 3329
            },
    )]
    for i in 0..MLKEM_N {
        /* Barrett reduction, giving signed canonical representative */
        let t = barrett_reduce(r.coeffs[i]);
        /* Conditional addition to get unsigned canonical representative */
        r.coeffs[i] = scalar_signed_to_unsigned_q(t);
    }
    proof! { same_residues(old(r).coeffs@, r.coeffs@); }

    assert_bound(&r.coeffs, 0, MLKEM_Q);
}

/// Convert a polynomial to unsigned canonical representatives.
///
/// The input coefficients can be arbitrary integers in i16. The output
/// coefficients are in \[0,1,..,MLKEM_Q-1\].
#[verus_spec(
    ensures
        polynomial_from_i16(final(r).coeffs@) == polynomial_from_i16(old(r).coeffs@),
        forall|i: int| 0 <= i < 256 ==> 0 <= #[trigger] final(r).coeffs@[i] < 3329,
)]
pub(crate) fn poly_reduce(r: &mut Poly) {
    let ret = poly_reduce_native(&mut r.coeffs);
    if ret == NativeResult::Success {
        proof! { reduce_native_refines(old(r).coeffs@, r.coeffs@); }
        assert_bound(&r.coeffs, 0, MLKEM_Q);
        return;
    }

    poly_reduce_c(r);
}

/// Add two polynomials in place.
///
/// The coefficients of `r` and `b` must be such that the addition does not
/// overflow.
#[verus_spec(
    requires
        polynomial_add_fits_i16(old(r).coeffs@, b.coeffs@),
    ensures
        polynomial_from_i16(final(r).coeffs@) == polynomial_add(
            polynomial_from_i16(old(r).coeffs@),
            polynomial_from_i16(b.coeffs@),
        ),
        forall|i: int| 0 <= i < 256 ==>
            #[trigger] final(r).coeffs@[i] == old(r).coeffs@[i] + b.coeffs@[i],
)]
pub(crate) fn poly_add(r: &mut Poly, b: &Poly) {
    #[verus_spec(
        invariant
            polynomial_add_fits_i16(old(r).coeffs@, b.coeffs@),
            polynomial_add_progress(r.coeffs@, old(r).coeffs@, b.coeffs@, i),
    )]
    for i in 0..MLKEM_N {
        /* The preconditions imply that the addition stays within i16. */
        r.coeffs[i] += b.coeffs[i];
    }
    proof! { polynomial_add_progress_refines(r.coeffs@, old(r).coeffs@, b.coeffs@); }
}

/// Subtract two polynomials; no modular reduction is performed.
///
/// The coefficients of `r` and `b` must be such that the subtraction does not
/// overflow.
#[verus_spec(
    requires
        polynomial_sub_fits_i16(old(r).coeffs@, b.coeffs@),
    ensures
        polynomial_from_i16(final(r).coeffs@) == polynomial_sub(
            polynomial_from_i16(old(r).coeffs@),
            polynomial_from_i16(b.coeffs@),
        ),
        forall|i: int| 0 <= i < 256 ==>
            #[trigger] final(r).coeffs@[i] == old(r).coeffs@[i] - b.coeffs@[i],
)]
pub(crate) fn poly_sub(r: &mut Poly, b: &Poly) {
    #[verus_spec(
        invariant
            polynomial_sub_fits_i16(old(r).coeffs@, b.coeffs@),
            polynomial_sub_progress(r.coeffs@, old(r).coeffs@, b.coeffs@, i),
    )]
    for i in 0..MLKEM_N {
        /* The preconditions imply that the subtraction stays within i16. */
        r.coeffs[i] -= b.coeffs[i];
    }
    proof! { polynomial_sub_progress_refines(r.coeffs@, old(r).coeffs@, b.coeffs@); }
}

#[verus_spec(
    ensures
        mulcache_represents(
            false,
            final(x).coeffs@,
            polynomial_from_ntt_order(false, a.coeffs@),
        ),
)]
pub(crate) fn poly_mulcache_compute_c(x: &mut PolyMulcache, a: &Poly) {
    proof_decl! { let ghost p = polynomial_from_ntt_order(false, a.coeffs@); }
    #[verus_spec(
        invariant
            p == polynomial_from_ntt_order(false, a.coeffs@),
            forall|j: int| 0 <= j < 2 * i ==> {
                &&& zq(#[trigger] x.coeffs@[j] as int) == cached_product(p, j as nat)
                &&& -3329 < x.coeffs@[j] < 3329
            },
    )]
    for i in 0..MLKEM_N / 4 {
        proof! { zetas_entry((64 + i) as nat); }
        x.coeffs[2 * i] = fqmul(a.coeffs[4 * i + 1], ZETAS[64 + i]);
        /* The values in zeta table are <= MLKEM_Q in absolute value,
         * so the negation in i16 is safe. */
        x.coeffs[2 * i + 1] = fqmul(a.coeffs[4 * i + 3], -ZETAS[64 + i]);
        proof! {
            mulcache_c_step(
                a.coeffs@,
                i as nat,
                zetas()[64 + i],
                x.coeffs@[2 * i],
                x.coeffs@[2 * i + 1],
            );
        }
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
#[verus_spec(
    ensures
        mulcache_represents(
            backend::custom_ntt_order(),
            final(x).coeffs@,
            polynomial_from_ntt_order(backend::custom_ntt_order(), a.coeffs@),
        ),
)]
pub(crate) fn poly_mulcache_compute(x: &mut PolyMulcache, a: &Poly) {
    let ret = poly_mulcache_compute_native(&mut x.coeffs, &a.coeffs);
    if ret == NativeResult::Success {
        proof! { mulcache_native_refines(a.coeffs@, x.coeffs@); }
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
#[verus_spec(
    requires
        0 < len,
        start + 2 * len <= 256,
        -1665 < zeta < 1665,
        0 < bound <= 7 * 3329,
        seq_abs_bound(old(r)@, 0, start as int, bound + 3329),
        seq_abs_bound(old(r)@, start as int, 256, bound as int),
    ensures
        forall|i: int| 0 <= i < 256 && !(start <= i < start + 2 * len)
            ==> #[trigger] final(r)@[i] == old(r)@[i],
        forall|i: int| start <= i < start + len ==> ntt_butterfly(
            old(r)@[i],
            old(r)@[i + len],
            montgomery_decode(zeta as int),
            bound as int,
            #[trigger] final(r)@[i],
            final(r)@[i + len],
        ),
        seq_abs_bound(final(r)@, 0, start + 2 * len, bound + 3329),
        seq_abs_bound(final(r)@, start + 2 * len, 256, bound as int),
)]
fn ntt_butterfly_block(r: &mut [i16; MLKEM_N], zeta: i16, start: usize, len: usize, bound: i32) {
    assert_abs_bound(&r[..start], bound + MLKEM_Q);
    assert_abs_bound(&r[start..], bound);
    /* With this, the compiler omits the bounds checks in the loop. */
    assert!(start + 2 * len <= MLKEM_N);
    proof_decl! { let ghost twiddle = montgomery_decode(zeta as int); }
    #[verus_spec(
        invariant
            0 < len,
            start + 2 * len <= 256,
            -1665 < zeta < 1665,
            0 < bound <= 7 * 3329,
            twiddle == montgomery_decode(zeta as int),
            seq_abs_bound(old(r)@, start as int, 256, bound as int),
            forall|i: int| 0 <= i < 256 && !(start <= i < j) && !(start + len <= i < j + len)
                ==> #[trigger] r@[i] == old(r)@[i],
            forall|i: int| start <= i < j ==> ntt_butterfly(
                old(r)@[i],
                old(r)@[i + len],
                twiddle,
                bound as int,
                #[trigger] r@[i],
                r@[i + len],
            ),
    )]
    for j in start..start + len {
        proof_decl! {
            let ghost a = r@[j as int];
            let ghost b = r@[j + len];
        }
        proof! {
            assert(a == old(r)@[j as int] && b == old(r)@[j + len]);
            assert(-bound < a < bound);
        }
        let t = fqmul(r[j + len], zeta);
        /* The precondition implies that the arithmetic does not overflow. */
        r[j + len] = r[j] - t;
        r[j] += t;
        proof! {
            ntt_butterfly_intro(a, b, t, twiddle, bound as int, r@[j as int], r@[j + len]);
        }
    }
    proof! {
        assert forall|i: int| start + len <= i < start + 2 * len implies
            -(bound + 3329) < #[trigger] r@[i] < bound + 3329 by {
            assert(-(bound + 3329) < r@[i - len]);
        }
    }
}

/// Compute one layer of forward NTT
/// Parameters:
/// - r: Base of polynomial
/// - layer: Variable indicating which layer is being applied.
#[inline(always)]
#[verus_spec(
    requires
        1 <= layer <= 7,
        seq_abs_bound(old(r)@, 0, 256, layer * 3329),
    ensures
        zq_seq(final(r)@) == forward_layer(zq_seq(old(r)@), layer as nat),
        seq_abs_bound(final(r)@, 0, 256, (layer + 1) * 3329),
)]
fn ntt_layer(r: &mut [i16; MLKEM_N], layer: u32) {
    /* Twiddle factors for layer n are at indices 2^(n-1)..2^n-1. */
    proof_decl! { let ghost mut blocks = 0nat; }
    proof! { ntt_layer_shifts(layer); }
    let mut k = 1 << (layer - 1);
    let len = MLKEM_N >> layer;
    let mut start = 0;
    #[verus_spec(
        invariant
            1 <= layer <= 7,
            len == ntt_layer_len(layer as nat),
            start == blocks * (2 * ntt_layer_len(layer as nat)),
            start <= 256,
            k == ntt_layer_block_count(layer as nat) + blocks,
            layer_progress(
                r@, old(r)@, forward_layer(zq_seq(old(r)@), layer as nat), start as int,
            ),
            seq_abs_bound(r@, 0, start as int, (layer + 1) * 3329),
            seq_abs_bound(r@, start as int, 256, layer * 3329),
        decreases 256 - start,
    )]
    while start < MLKEM_N {
        proof_decl! { let ghost before = r@; }
        proof! {
            ntt_layer_block(layer as nat, blocks);
            zetas_entry(k as nat);
        }
        let zeta = ZETAS[k];
        k += 1;
        ntt_butterfly_block(r, zeta, start, len, layer as i32 * MLKEM_Q);
        start += 2 * len;
        proof! {
            forward_layer_step(
                before, r@, old(r)@, layer as nat, blocks, layer as int * 3329,
            );
            blocks = blocks + 1;
        }
    }
    proof! {
        assert(zq_seq(r@) =~= forward_layer(zq_seq(old(r)@), layer as nat));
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
#[verus_spec(
    requires
        seq_abs_bound(old(p).coeffs@, 0, 256, 3329),
    ensures
        polynomial_from_ntt_order(false, final(p).coeffs@)
            == NTT(polynomial_from_i16(old(p).coeffs@)),
        seq_abs_bound(final(p).coeffs@, 0, 256, 8int * 3329),
)]
pub(crate) fn poly_ntt_c(p: &mut Poly) {
    assert_abs_bound(&p.coeffs, MLKEM_Q);

    let r = &mut p.coeffs;

    proof! { ntt_stage_start(zq_seq(r@)); }
    #[verus_spec(it =>
        invariant
            zq_seq(r@) == ntt_stage(zq_seq(old(p).coeffs@), it.index@ as nat),
            seq_abs_bound(r@, 0, 256, (it.index@ + 1) * 3329),
    )]
    for layer in 1..=7 {
        ntt_layer(r, layer);
        proof! { ntt_stage_step(zq_seq(old(p).coeffs@), layer as nat); }
    }
    proof! { ntt_c_refines(old(p).coeffs@, r@); }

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
#[verus_spec(
    requires
        seq_abs_bound(old(r).coeffs@, 0, 256, 3329),
    ensures
        polynomial_from_ntt_order(backend::custom_ntt_order(), final(r).coeffs@)
            == NTT(polynomial_from_i16(old(r).coeffs@)),
        seq_abs_bound(final(r).coeffs@, 0, 256, 8int * 3329),
)]
pub(crate) fn poly_ntt(r: &mut Poly) {
    assert_abs_bound(&r.coeffs, MLKEM_Q);
    let ret = ntt_native(&mut r.coeffs);
    if ret == NativeResult::Success {
        proof! { ntt_native_refines(old(r).coeffs@, r.coeffs@); }
        assert_abs_bound(&r.coeffs, NTT_BOUND);
        return;
    }

    poly_ntt_c(r);
}

/// Compute one layer of inverse NTT
#[inline(always)]
#[verus_spec(
    requires
        1 <= layer <= 7,
        seq_abs_bound(old(r)@, 0, 256, 3329),
    ensures
        zq_seq(final(r)@) == inverse_layer(zq_seq(old(r)@), layer as nat),
        seq_abs_bound(final(r)@, 0, 256, 3329),
)]
fn invntt_layer(r: &mut [i16; MLKEM_N], layer: u32) {
    proof_decl! { let ghost mut blocks = 0nat; }
    proof! {
        ntt_layer_shifts(layer);
        ntt_layer_geometry(layer as nat);
    }
    let len = MLKEM_N >> layer;
    let mut k = (1 << layer) - 1;
    let mut start = 0;
    #[verus_spec(
        invariant
            1 <= layer <= 7,
            len == ntt_layer_len(layer as nat),
            start == blocks * (2 * ntt_layer_len(layer as nat)),
            start <= 256,
            k == pow2(layer as nat) - 1 - blocks,
            layer_progress(
                r@, old(r)@, inverse_layer(zq_seq(old(r)@), layer as nat), start as int,
            ),
            seq_abs_bound(r@, 0, 256, 3329),
        decreases 256 - start,
    )]
    while start < MLKEM_N {
        proof_decl! { let ghost before = r@; }
        proof! {
            ntt_layer_block(layer as nat, blocks);
            zetas_entry(k as nat);
        }
        let zeta = ZETAS[k];
        k -= 1;
        /* With this, the compiler omits the bounds checks in the loop. */
        assert!(start + 2 * len <= MLKEM_N);
        proof_decl! { let ghost twiddle = montgomery_decode(zeta as int); }
        #[verus_spec(
            invariant
                0 < len,
                start + 2 * len <= 256,
                -1665 < zeta < 1665,
                twiddle == montgomery_decode(zeta as int),
                seq_abs_bound(before, 0, 256, 3329),
                forall|i: int| 0 <= i < 256 && !(start <= i < j) && !(start + len <= i < j + len)
                    ==> #[trigger] r@[i] == before[i],
                forall|i: int| start <= i < j ==> invntt_butterfly(
                    before[i],
                    before[i + len],
                    twiddle,
                    #[trigger] r@[i],
                    r@[i + len],
                ),
        )]
        for j in start..start + len {
            proof_decl! {
                let ghost a = r@[j as int];
                let ghost b = r@[j + len];
            }
            proof! {
                assert(a == before[j as int] && b == before[j + len]);
                assert(-3329 < a < 3329 && -3329 < b < 3329);
            }
            let t = r[j];
            /* The preconditions imply that the arithmetic does not overflow. */
            r[j] = barrett_reduce(t + r[j + len]);
            r[j + len] -= t;
            r[j + len] = fqmul(r[j + len], zeta);
            proof! { invntt_butterfly_intro(a, b, twiddle, r@[j as int], r@[j + len]); }
        }
        proof! {
            assert forall|i: int| 0 <= i < 256 implies -3329 < #[trigger] r@[i] < 3329 by {
                if start + len <= i < start + 2 * len {
                    assert(-3329 < r@[i - len]);
                }
            }
            inverse_layer_step(before, r@, old(r)@, layer as nat, blocks);
        }
        start += 2 * len;
        proof! { blocks = blocks + 1; }
    }
    proof! {
        assert(zq_seq(r@) =~= inverse_layer(zq_seq(old(r)@), layer as nat));
    }
}

#[verus_spec(
    ensures
        polynomial_from_i16(final(p).coeffs@) == inverse_ntt_tomont(
            polynomial_from_ntt_order(false, old(p).coeffs@),
        ),
        seq_abs_bound(final(p).coeffs@, 0, 256, 8int * 3329),
)]
pub(crate) fn poly_invntt_tomont_c(p: &mut Poly) {
    const F: i16 = 1441; /* check-magic: 1441 == pow(2,32 - 7,MLKEM_Q) */
    let r = &mut p.coeffs;

    /*
     * Scale input polynomial to account for Montgomery factor
     * and NTT twist. This also brings coefficients down to
     * absolute value < MLKEM_Q.
     */
    #[verus_spec(
        invariant
            F == 1441,
            forall|i: int| j <= i < 256 ==> #[trigger] r@[i] == old(p).coeffs@[i],
            forall|i: int| 0 <= i < j ==> {
                &&& zq(#[trigger] r@[i] as int)
                    == zq_mul(zq(old(p).coeffs@[i] as int), montgomery_decode(1441))
                &&& -3329 < r@[i] < 3329
            },
    )]
    for j in 0..MLKEM_N {
        r[j] = fqmul(r[j], F);
    }
    proof_decl! { let ghost scaled = r@; }
    proof! { inverse_ntt_stage_start(zq_seq(scaled)); }

    /* Run the invNTT layers */
    #[verus_spec(it =>
        invariant
            zq_seq(r@) == inverse_ntt_stage(zq_seq(scaled), (7 - it.index@) as nat),
            seq_abs_bound(r@, 0, 256, 3329),
    )]
    for layer in (1..=7).rev() {
        invntt_layer(r, layer);
        proof! { inverse_ntt_stage_step(zq_seq(scaled), layer as nat); }
    }
    proof! { invntt_c_refines(old(p).coeffs@, scaled, r@); }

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
#[verus_spec(
    ensures
        polynomial_from_i16(final(r).coeffs@) == inverse_ntt_tomont(
            polynomial_from_ntt_order(backend::custom_ntt_order(), old(r).coeffs@),
        ),
        seq_abs_bound(final(r).coeffs@, 0, 256, 8int * 3329),
)]
pub(crate) fn poly_invntt_tomont(r: &mut Poly) {
    let ret = intt_native(&mut r.coeffs);
    if ret == NativeResult::Success {
        proof! { invntt_native_refines(old(r).coeffs@, r.coeffs@); }
        assert_abs_bound(&r.coeffs, INVNTT_BOUND);
        return;
    }

    poly_invntt_tomont_c(r);
}
