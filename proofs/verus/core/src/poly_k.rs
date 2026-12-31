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
#[cfg(verus_only)]
use crate::{
    assumptions::backend,
    lemmas::{
        algebra::*, basemul::*, montgomery::*, mulcache::*, ntt_order::polynomial_from_ntt_order,
        polyvec::*, views::*,
    },
    specs::{
        algebra::*,
        fips203::{encoding::*, hash::PRF_eta, ntt::*, sampling::*},
    },
};
#[cfg(verus_only)]
use vstd::prelude::*;

/// Vector of MLKEM_K polynomials.
#[verus_verify]
#[repr(C, align(32))]
pub(crate) struct Polyvec {
    /// Component polynomials.
    pub(crate) vec: [Poly; MLKEM_K],
}

/// MLKEM_K x MLKEM_K matrix of polynomials.
#[verus_verify]
#[repr(C, align(32))]
pub(crate) struct Polymat {
    /// Rows of the matrix.
    pub(crate) vec: [Polyvec; MLKEM_K],
}

/// Vector of MLKEM_K PolyMulcache entries.
#[verus_verify]
#[repr(C, align(32))]
pub(crate) struct PolyvecMulcache {
    /// Per-component caches.
    pub(crate) vec: [PolyMulcache; MLKEM_K],
}

#[cfg(verus_only)]
verus! {

/// `cache` holds the mulcaches of `v`, which is in NTT domain.
pub(crate) open spec fn polyvec_mulcache_represents(
    cache: Seq<PolyMulcache>,
    v: Seq<Poly>,
) -> bool {
    forall|k: int| 0 <= k < MLKEM_K ==> mulcache_represents(
        backend::custom_ntt_order(),
        #[trigger] cache[k].coeffs@,
        poly_ntt_view(v[k]),
    )
}

pub(crate) open spec fn polymat_view(a: Polymat) -> NttMatrix<MLKEM_K> {
    NttMatrix { rows: Seq::new(MLKEM_K as nat, |i: int| polyvec_view(a.vec@[i].vec@)) }
}

pub(crate) open spec fn polymat_ntt_view(a: Polymat) -> NttMatrix<MLKEM_K> {
    NttMatrix { rows: Seq::new(MLKEM_K as nat, |i: int| polyvec_ntt_view(a.vec@[i].vec@)) }
}

} // verus!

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
#[verus_spec(
    requires
        polyvec_bound(a.vec@, 0, 3329),
    ensures
        final(r)@ == encode_vector(
            compress_vector(polyvec_view::<MLKEM_K>(a.vec@), MLKEM_DU as nat),
            MLKEM_DU as nat,
        ),
)]
pub(crate) fn polyvec_compress_du(r: &mut [u8; MLKEM_POLYVECCOMPRESSEDBYTES_DU], a: &Polyvec) {
    assert_bound_2d(&a.vec, 0, MLKEM_Q);

    proof! { polyvec_view_valid::<MLKEM_K>(a.vec@); }
    proof_decl! {
        let ghost F = compress_vector(polyvec_view::<MLKEM_K>(a.vec@), MLKEM_DU as nat);
    }
    #[verus_spec(
        invariant
            polyvec_bound(a.vec@, 0, 3329),
            F == compress_vector(polyvec_view::<MLKEM_K>(a.vec@), MLKEM_DU as nat),
            encode_vector_progress(r@, F, MLKEM_DU as nat, i as int),
    )]
    for i in 0..MLKEM_K {
        proof_decl! { let ghost before = r@; }
        poly_compress_du(r.chunk_mut(i), &a.vec[i]);
        proof! { encode_vector_step(before, r@, F, MLKEM_DU as nat, i as int); }
    }
    proof! { encode_vector_refines(r@, F, MLKEM_DU as nat); }
}

/// De-serialize and decompress vector of polynomials; approximate inverse of
/// polyvec_compress_du. The coefficients of `r` are unsigned canonical.
#[verus_spec(
    ensures
        polyvec_view(final(r).vec@) == decompress_vector::<MLKEM_K>(
            decode_vector(a@, MLKEM_DU as nat, MLKEM_K as nat),
            MLKEM_DU as nat,
        ),
        polyvec_bound(final(r).vec@, 0, 3329),
)]
pub(crate) fn polyvec_decompress_du(r: &mut Polyvec, a: &[u8; MLKEM_POLYVECCOMPRESSEDBYTES_DU]) {
    #[verus_spec(
        invariant
            forall|k: int| 0 <= k < i ==> poly_view(#[trigger] r.vec@[k])
                == decompress_polynomial(
                ByteDecode_d(
                    a@.subrange(k * (32 * MLKEM_DU), k * (32 * MLKEM_DU) + 32 * MLKEM_DU),
                    MLKEM_DU as nat,
                ),
                MLKEM_DU as nat,
            ),
            forall|k: int| 0 <= k < i ==> poly_bound(#[trigger] r.vec@[k], 0, 3329),
    )]
    for i in 0..MLKEM_K {
        poly_decompress_du(&mut r.vec[i], a.chunk(i));
    }
    proof! { polyvec_decompress_refines::<MLKEM_K>(r.vec@, a@, MLKEM_DU as nat); }

    assert_bound_2d(&r.vec, 0, MLKEM_Q);
}

/// Serialize vector of polynomials.
///
/// The coefficients of `a` must be unsigned canonical.
#[verus_spec(
    requires
        polyvec_bound(a.vec@, 0, 3329),
    ensures
        final(r)@ == ByteEncode_12(polyvec_ntt_view::<MLKEM_K>(a.vec@)),
)]
pub(crate) fn polyvec_tobytes(r: &mut [u8; MLKEM_POLYVECBYTES], a: &Polyvec) {
    assert_bound_2d(&a.vec, 0, MLKEM_Q);

    proof! { polyvec_view_valid::<MLKEM_K>(a.vec@); }
    proof_decl! {
        let ghost F = polyvec_ntt_view::<MLKEM_K>(a.vec@).polynomials.map_values(
            |p: Polynomial| residues(p),
        );
    }
    #[verus_spec(
        invariant
            polyvec_bound(a.vec@, 0, 3329),
            F == polyvec_ntt_view::<MLKEM_K>(a.vec@).polynomials.map_values(
            |p: Polynomial| residues(p),
        ),
            encode_vector_progress(r@, F, 12, i as int),
    )]
    for i in 0..MLKEM_K {
        proof_decl! { let ghost before = r@; }
        poly_tobytes(r.chunk_mut(i), &a.vec[i]);
        proof! { encode_vector_step(before, r@, F, 12, i as int); }
    }
    proof! { encode_vector_refines(r@, F, 12); }
}

/// De-serialize vector of polynomials; inverse of polyvec_tobytes. The
/// coefficients of `r` are in 0 .. 4095.
#[verus_spec(
    ensures
        polyvec_ntt_view(final(r).vec@) == ByteDecode_12::<MLKEM_K>(a@),
        polyvec_bound(final(r).vec@, 0, 4096),
)]
pub(crate) fn polyvec_frombytes(r: &mut Polyvec, a: &[u8; MLKEM_POLYVECBYTES]) {
    #[verus_spec(
        invariant
            forall|k: int| 0 <= k < i ==> poly_ntt_view(#[trigger] r.vec@[k])
                == polynomial_from_ints(ByteDecode_d(a@.subrange(k * 384, k * 384 + 384), 12)),
            forall|k: int| 0 <= k < i ==> poly_bound(#[trigger] r.vec@[k], 0, 4096),
    )]
    for i in 0..MLKEM_K {
        poly_frombytes(&mut r.vec[i], a.chunk(i));
    }
    proof! { polyvec_frombytes_refines::<MLKEM_K>(r.vec@, a@); }

    assert_bound_2d(&r.vec, 0, MLKEM_UINT12_LIMIT);
}

/// Apply forward NTT to all elements of a vector of polynomials.
#[verus_spec(
    requires
        polyvec_abs_bound(old(r).vec@, 3329),
    ensures
        polyvec_ntt_view::<MLKEM_K>(final(r).vec@)
            == ntt_vector(polyvec_view::<MLKEM_K>(old(r).vec@)),
        polyvec_abs_bound(final(r).vec@, 8int * 3329),
)]
pub(crate) fn polyvec_ntt(r: &mut Polyvec) {
    #[verus_spec(
        invariant
            polyvec_abs_bound(old(r).vec@, 3329),
            forall|k: int| i <= k < MLKEM_K ==> #[trigger] r.vec@[k] == old(r).vec@[k],
            forall|k: int| 0 <= k < i ==> poly_ntt_view(#[trigger] r.vec@[k])
                == NTT(poly_view(old(r).vec@[k])),
            forall|k: int| 0 <= k < i ==> poly_abs_bound(#[trigger] r.vec@[k], 8int * 3329),
    )]
    for i in 0..MLKEM_K {
        poly_ntt(&mut r.vec[i]);
    }
    proof! { polyvec_ntt_refines::<MLKEM_K>(old(r).vec@, r.vec@); }

    assert_abs_bound_2d(&r.vec, NTT_BOUND);
}

/// Apply inverse NTT to all elements of a vector of polynomials and multiply
/// by Montgomery factor 2^16.
#[verus_spec(
    ensures
        polyvec_view::<MLKEM_K>(final(r).vec@)
            == inverse_ntt_tomont_vector(polyvec_ntt_view::<MLKEM_K>(old(r).vec@)),
        polyvec_abs_bound(final(r).vec@, 8int * 3329),
)]
pub(crate) fn polyvec_invntt_tomont(r: &mut Polyvec) {
    #[verus_spec(
        invariant
            forall|k: int| i <= k < MLKEM_K ==> #[trigger] r.vec@[k] == old(r).vec@[k],
            forall|k: int| 0 <= k < i ==> poly_view(#[trigger] r.vec@[k])
                == inverse_ntt_tomont(poly_ntt_view(old(r).vec@[k])),
            forall|k: int| 0 <= k < i ==> poly_abs_bound(#[trigger] r.vec@[k], 8int * 3329),
    )]
    for i in 0..MLKEM_K {
        poly_invntt_tomont(&mut r.vec[i]);
    }
    proof! { polyvec_invntt_refines::<MLKEM_K>(old(r).vec@, r.vec@); }

    assert_abs_bound_2d(&r.vec, INVNTT_BOUND);
}

#[verus_spec(
    requires
        !backend::custom_ntt_order(),
        polyvec_bound(a.vec@, 0, 4096),
        polyvec_mulcache_represents(b_cache.vec@, b.vec@),
    ensures
        poly_ntt_view(*final(r)) == basemul_result(
            polyvec_ntt_view::<MLKEM_K>(a.vec@),
            polyvec_ntt_view::<MLKEM_K>(b.vec@),
        ),
)]
pub(crate) fn polyvec_basemul_acc_montgomery_cached_c(
    r: &mut Poly,
    a: &Polyvec,
    b: &Polyvec,
    b_cache: &PolyvecMulcache,
) {
    assert_bound_2d(&a.vec, 0, MLKEM_UINT12_LIMIT);

    proof_decl! {
        let ghost av = polyvec_ntt_view::<MLKEM_K>(a.vec@);
        let ghost bv = polyvec_ntt_view::<MLKEM_K>(b.vec@);
        let ghost res = basemul_result(av, bv).coefficients;
    }
    proof! {
        polyvec_view_valid::<MLKEM_K>(a.vec@);
        polyvec_view_valid::<MLKEM_K>(b.vec@);
    }
    #[verus_spec(
        invariant
            !backend::custom_ntt_order(),
            polyvec_bound(a.vec@, 0, 4096),
            polyvec_mulcache_represents(b_cache.vec@, b.vec@),
            av == polyvec_ntt_view::<MLKEM_K>(a.vec@),
            bv == polyvec_ntt_view::<MLKEM_K>(b.vec@),
            res == basemul_result(av, bv).coefficients,
            av.valid(),
            bv.valid(),
            forall|j: int| 0 <= j < 2 * i ==>
                zq(#[trigger] r.coeffs@[j] as int) == res[j],
    )]
    for i in 0..MLKEM_N / 2 {
        let mut t = [0i32; 2];
        /* Every iteration adds two products of absolute value at most
         * 2^12 * 2^15 to each of t[0] and t[1]. */
        #[verus_spec(
            invariant
                i < 128,
                !backend::custom_ntt_order(),
                polyvec_bound(a.vec@, 0, 4096),
                polyvec_mulcache_represents(b_cache.vec@, b.vec@),
                av == polyvec_ntt_view::<MLKEM_K>(a.vec@),
                bv == polyvec_ntt_view::<MLKEM_K>(b.vec@),
                basemul_sum(av, bv, i as nat, k as nat, t@[0] as int, t@[1] as int),
                -(k * 0x1000_0000) <= t@[0] <= k * 0x1000_0000,
                -(k * 0x1000_0000) <= t@[1] <= k * 0x1000_0000,
        )]
        for k in 0..MLKEM_K {
            proof! {
                basemul_c_step::<MLKEM_K>(
                    a.vec@,
                    b.vec@,
                    b_cache.vec@[k as int],
                    i as nat,
                    k as nat,
                    t@[0] as int,
                    t@[1] as int,
                );
            }
            let a0 = i32::from(a.vec[k].coeffs[2 * i]);
            let a1 = i32::from(a.vec[k].coeffs[2 * i + 1]);
            let b0 = i32::from(b.vec[k].coeffs[2 * i]);
            let b1 = i32::from(b.vec[k].coeffs[2 * i + 1]);
            t[0] += a1 * i32::from(b_cache.vec[k].coeffs[i]);
            t[0] += a0 * b0;
            t[1] += a0 * b1;
            t[1] += a1 * b0;
        }
        proof! { basemul_output(av, bv, i as nat, t@[0] as int, t@[1] as int); }
        r.coeffs[2 * i] = montgomery_reduce(t[0]);
        r.coeffs[2 * i + 1] = montgomery_reduce(t[1]);
    }
    proof! {
        reveal(polynomial_from_ntt_order);
        poly_view_valid(*r);
        basemul_from_pairs(poly_ntt_view(*r), av, bv);
    }
}

/// Scalar product of two vectors of polynomials in NTT domain, using mulcache
/// for second operand.
///
/// The coefficients of `a` must be in 0 .. 4095. No bounds guarantees for the
/// coefficients of the result.
#[verus_spec(
    requires
        polyvec_bound(a.vec@, 0, 4096),
        polyvec_mulcache_represents(b_cache.vec@, b.vec@),
    ensures
        poly_ntt_view(*final(r)) == basemul_result(
            polyvec_ntt_view::<MLKEM_K>(a.vec@),
            polyvec_ntt_view::<MLKEM_K>(b.vec@),
        ),
)]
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
        proof! {
            basemul_native_refines::<MLKEM_K>(a.vec@, b.vec@, b_cache.vec@, *r);
        }
        return;
    }

    polyvec_basemul_acc_montgomery_cached_c(r, a, b, b_cache);
}

/// Computes the mulcache for a vector of polynomials in NTT domain.
#[verus_spec(
    ensures
        polyvec_mulcache_represents(final(x).vec@, a.vec@),
)]
pub(crate) fn polyvec_mulcache_compute(x: &mut PolyvecMulcache, a: &Polyvec) {
    #[verus_spec(
        invariant
            forall|k: int| 0 <= k < i ==> mulcache_represents(
                backend::custom_ntt_order(),
                #[trigger] x.vec@[k].coeffs@,
                poly_ntt_view(a.vec@[k]),
            ),
    )]
    for i in 0..MLKEM_K {
        poly_mulcache_compute(&mut x.vec[i], &a.vec[i]);
    }
}

/// Applies Barrett reduction to each coefficient of each element of a vector
/// of polynomials. The result is unsigned canonical.
#[verus_spec(
    ensures
        polyvec_view::<MLKEM_K>(final(r).vec@) == polyvec_view::<MLKEM_K>(old(r).vec@),
        polyvec_ntt_view::<MLKEM_K>(final(r).vec@) == polyvec_ntt_view::<MLKEM_K>(old(r).vec@),
        polyvec_bound(final(r).vec@, 0, 3329),
)]
pub(crate) fn polyvec_reduce(r: &mut Polyvec) {
    #[verus_spec(
        invariant
            forall|k: int| i <= k < MLKEM_K ==> #[trigger] r.vec@[k] == old(r).vec@[k],
            forall|k: int| 0 <= k < i ==> poly_view(#[trigger] r.vec@[k])
                == poly_view(old(r).vec@[k]),
            forall|k: int| 0 <= k < i ==> poly_bound(#[trigger] r.vec@[k], 0, 3329),
    )]
    for i in 0..MLKEM_K {
        poly_reduce(&mut r.vec[i]);
    }
    proof! { polyvec_reduce_refines::<MLKEM_K>(old(r).vec@, r.vec@); }

    assert_bound_2d(&r.vec, 0, MLKEM_Q);
}

/// Add vectors of polynomials.
#[verus_spec(
    requires
        forall|k: int, i: int| 0 <= k < MLKEM_K && 0 <= i < 256 ==>
            -32768 <= #[trigger] old(r).vec@[k].coeffs@[i] + b.vec@[k].coeffs@[i] <= 32767,
    ensures
        polyvec_view::<MLKEM_K>(final(r).vec@) == add_vectors(
            polyvec_view::<MLKEM_K>(old(r).vec@),
            polyvec_view::<MLKEM_K>(b.vec@),
        ),
        polyvec_ntt_view::<MLKEM_K>(final(r).vec@) == add_vectors(
            polyvec_ntt_view::<MLKEM_K>(old(r).vec@),
            polyvec_ntt_view::<MLKEM_K>(b.vec@),
        ),
        forall|k: int, i: int| 0 <= k < MLKEM_K && 0 <= i < 256 ==>
            #[trigger] final(r).vec@[k].coeffs@[i]
                == old(r).vec@[k].coeffs@[i] + b.vec@[k].coeffs@[i],
)]
pub(crate) fn polyvec_add(r: &mut Polyvec, b: &Polyvec) {
    #[verus_spec(
        invariant
            forall|k: int, j: int| 0 <= k < MLKEM_K && 0 <= j < 256 ==>
                -32768 <= #[trigger] old(r).vec@[k].coeffs@[j] + b.vec@[k].coeffs@[j] <= 32767,
            forall|k: int| i <= k < MLKEM_K ==> #[trigger] r.vec@[k] == old(r).vec@[k],
            forall|k: int| 0 <= k < i ==> poly_view(#[trigger] r.vec@[k])
                == polynomial_add(poly_view(old(r).vec@[k]), poly_view(b.vec@[k])),
            forall|k: int| 0 <= k < i ==>
                poly_is_sum(#[trigger] r.vec@[k], old(r).vec@[k], b.vec@[k]),
    )]
    for i in 0..MLKEM_K {
        poly_add(&mut r.vec[i], &b.vec[i]);
    }
    proof! { polyvec_add_refines::<MLKEM_K>(old(r).vec@, b.vec@, r.vec@); }
}

/// In-place conversion of all coefficients of a polynomial vector from the
/// normal domain to the Montgomery domain.
#[verus_spec(
    ensures
        polyvec_view::<MLKEM_K>(final(r).vec@)
            == polyvec_to_montgomery(polyvec_view::<MLKEM_K>(old(r).vec@)),
        polyvec_ntt_view::<MLKEM_K>(final(r).vec@)
            == polyvec_to_montgomery(polyvec_ntt_view::<MLKEM_K>(old(r).vec@)),
        polyvec_abs_bound(final(r).vec@, 3329),
)]
pub(crate) fn polyvec_tomont(r: &mut Polyvec) {
    #[verus_spec(
        invariant
            forall|k: int| i <= k < MLKEM_K ==> #[trigger] r.vec@[k] == old(r).vec@[k],
            forall|k: int| 0 <= k < i ==> poly_view(#[trigger] r.vec@[k])
                == polynomial_to_montgomery(poly_view(old(r).vec@[k])),
            forall|k: int| 0 <= k < i ==> poly_abs_bound(#[trigger] r.vec@[k], 3329),
    )]
    for i in 0..MLKEM_K {
        poly_tomont(&mut r.vec[i]);
    }
    proof! { polyvec_tomont_refines::<MLKEM_K>(old(r).vec@, r.vec@); }

    assert_abs_bound_2d(&r.vec, MLKEM_Q);
}

/// Batch sample four polynomials deterministically from a seed and nonces,
/// with output polynomials close to centered binomial distribution with
/// parameter MLKEM_ETA1. The last output is optional.
#[allow(clippy::too_many_arguments)]
#[verus_spec(result =>
    ensures
        result is Ok,
        poly_view(*final(r0))
            == SamplePolyCBD_eta(PRF_eta(seed@, nonce0, MLKEM_ETA1 as nat), MLKEM_ETA1 as nat),
        poly_abs_bound(*final(r0), MLKEM_ETA1 + 1),
        poly_view(*final(r1))
            == SamplePolyCBD_eta(PRF_eta(seed@, nonce1, MLKEM_ETA1 as nat), MLKEM_ETA1 as nat),
        poly_abs_bound(*final(r1), MLKEM_ETA1 + 1),
        poly_view(*final(r2))
            == SamplePolyCBD_eta(PRF_eta(seed@, nonce2, MLKEM_ETA1 as nat), MLKEM_ETA1 as nat),
        poly_abs_bound(*final(r2), MLKEM_ETA1 + 1),
        r3 is Some ==> poly_view(*final(r3->0))
            == SamplePolyCBD_eta(PRF_eta(seed@, nonce3, MLKEM_ETA1 as nat), MLKEM_ETA1 as nat),
        r3 is Some ==> poly_abs_bound(*final(r3->0), MLKEM_ETA1 + 1),
)]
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
    proof! {
        assert(extkey@@[0]@.subrange(0, 32) =~= seed@);
        assert(extkey@@[1]@.subrange(0, 32) =~= seed@);
        assert(extkey@@[2]@.subrange(0, 32) =~= seed@);
        assert(extkey@@[3]@.subrange(0, 32) =~= seed@);
        prf_eta_prefix(extkey@@[0]@, seed@, nonce0, MLKEM_ETA1 as nat, MLKEM_ETA1 as nat);
        prf_eta_prefix(extkey@@[1]@, seed@, nonce1, MLKEM_ETA1 as nat, MLKEM_ETA1 as nat);
        prf_eta_prefix(extkey@@[2]@, seed@, nonce2, MLKEM_ETA1 as nat, MLKEM_ETA1 as nat);
        prf_eta_prefix(extkey@@[3]@, seed@, nonce3, MLKEM_ETA1 as nat, MLKEM_ETA1 as nat);
    }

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
#[verus_spec(result =>
    ensures
        result is Ok,
        poly_view(*final(r)) == SamplePolyCBD_eta(PRF_eta(seed@, nonce, 2), 2),
        poly_abs_bound(*final(r), 3),
)]
pub(crate) fn poly_getnoise_eta2(
    r: &mut Poly,
    seed: &[u8; MLKEM_SYMBYTES],
    nonce: u8,
) -> Result<(), Error> {
    let mut buf = Alloc::<[u8; MLKEM_ETA2 * MLKEM_N / 4]>::new();
    let mut extkey = Alloc::<[u8; MLKEM_SYMBYTES + 1]>::new();

    extkey[..MLKEM_SYMBYTES].copy_from_slice(seed);
    extkey[MLKEM_SYMBYTES] = nonce;
    proof! {
        assert(extkey@@.subrange(0, 32) =~= seed@);
        assert(extkey@@.subrange(0, 33) =~= extkey@@);
        prf_eta_prefix(extkey@@, seed@, nonce, 2, 2);
    }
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
#[verus_spec(result =>
    ensures
        result is Ok,
        poly_view(*final(r0))
            == SamplePolyCBD_eta(PRF_eta(seed@, nonce0, MLKEM_ETA1 as nat), MLKEM_ETA1 as nat),
        poly_abs_bound(*final(r0), MLKEM_ETA1 + 1),
        poly_view(*final(r1))
            == SamplePolyCBD_eta(PRF_eta(seed@, nonce1, MLKEM_ETA1 as nat), MLKEM_ETA1 as nat),
        poly_abs_bound(*final(r1), MLKEM_ETA1 + 1),
        poly_view(*final(r2))
            == SamplePolyCBD_eta(PRF_eta(seed@, nonce2, 2), 2),
        poly_abs_bound(*final(r2), 3),
        poly_view(*final(r3))
            == SamplePolyCBD_eta(PRF_eta(seed@, nonce3, 2), 2),
        poly_abs_bound(*final(r3), 3),
)]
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
    proof! {
        assert(extkey@@[0]@.subrange(0, 32) =~= seed@);
        assert(extkey@@[1]@.subrange(0, 32) =~= seed@);
        assert(extkey@@[2]@.subrange(0, 32) =~= seed@);
        assert(extkey@@[3]@.subrange(0, 32) =~= seed@);
        prf_eta_prefix(extkey@@[0]@, seed@, nonce0, MLKEM_ETA1 as nat, MLKEM_ETA1 as nat);
        prf_eta_prefix(extkey@@[1]@, seed@, nonce1, MLKEM_ETA1 as nat, MLKEM_ETA1 as nat);
        prf_eta_prefix(extkey@@[2]@, seed@, nonce2, 2, MLKEM_ETA1 as nat);
        prf_eta_prefix(extkey@@[3]@, seed@, nonce3, 2, MLKEM_ETA1 as nat);
    }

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
