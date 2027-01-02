// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! K-PKE, the public-key encryption scheme inside ML-KEM; mirrors
//! `mlkem/src/indcpa.[ch]`, which has the specification of every function.
//! Compiled once per parameter set.

use super::params_k::*;
use super::poly_k::*;
use super::{poly_compress_dv, poly_decompress_dv};
use crate::common::*;
use crate::compress::*;
use crate::debug::*;
use crate::native::*;
use crate::params::*;
use crate::poly::*;
use crate::sampling::*;
use crate::symmetric::*;
use crate::verify::*;
#[cfg(verus_only)]
use crate::{
    assumptions::backend,
    lemmas::{
        basemul::basemul_result, hash::hash_len, kpke::*, matrix::*, montgomery::*, views::*,
    },
    specs::fips203::{encoding::*, hash::PRF_eta, ntt::*, pke::*, sampling::*},
};
#[cfg(verus_only)]
use vstd::{arithmetic::div_mod::lemma_fundamental_div_mod, prelude::*};

#[cfg(verus_only)]
verus! {

/// Entry `n` of the matrix, counted row by row.
spec fn polymat_entry(a: Polymat, n: int) -> Poly {
    a.vec@[n / MLKEM_K as int].vec@[n % MLKEM_K as int]
}

/// The first `count` entries of `a` are those of FIPS 203, and canonical. They
/// are in bitreversed order.
spec fn polymat_sampled(a: Polymat, seed: Seq<u8>, transposed: bool, count: int) -> bool {
    forall|n: int| 0 <= n < count ==> {
        &&& poly_view(#[trigger] polymat_entry(a, n))
            == generated_entry::<MLKEM_K>(seed, transposed, n)
        &&& poly_bound(polymat_entry(a, n), 0, 3329)
    }
}

proof fn polymat_sampled_refines(a: Polymat, seed: Seq<u8>, transposed: bool)
    requires
        seed.len() == 32,
        sampling_terminates::<MLKEM_K>(seed),
        polymat_sampled(a, seed, transposed, MLKEM_K * MLKEM_K),
    ensures
        polymat_view(a) == generate_matrix::<MLKEM_K>(seed, transposed),
        forall|i: int| 0 <= i < MLKEM_K ==> polyvec_bound(#[trigger] a.vec@[i].vec@, 0, 3329),
{
    let m = generate_matrix::<MLKEM_K>(seed, transposed);
    assert forall|i: int, j: int| 0 <= i < MLKEM_K && 0 <= j < MLKEM_K implies {
        &&& poly_view(#[trigger] a.vec@[i].vec@[j]) == m.rows[i].polynomials[j]
        &&& poly_bound(a.vec@[i].vec@[j], 0, 3329)
    } by {
        matrix_position(MLKEM_K as int, i, j);
        assert(polymat_entry(a, i * MLKEM_K + j) == a.vec@[i].vec@[j]);
    }
    generate_matrix_valid::<MLKEM_K>(seed, transposed);
    assert forall|i: int| 0 <= i < MLKEM_K implies polymat_view(a).rows[i] == m.rows[i] by {
        assert(polymat_view(a).rows[i].polynomials =~= m.rows[i].polynomials);
    }
    assert(polymat_view(a).rows =~= m.rows);
}

} // verus!

/// Serialize the public key as the concatenation of the serialized vector of
/// polynomials pk and the public seed used to generate the matrix A.
#[verus_spec(
    requires
        polyvec_bound(pk.vec@, 0, 3329),
    ensures
        final(r)@ == ByteEncode_12(polyvec_ntt_view::<MLKEM_K>(pk.vec@)) + seed@,
)]
fn pack_pk(r: &mut [u8; MLKEM_INDCPA_PUBLICKEYBYTES], pk: &Polyvec, seed: &[u8; MLKEM_SYMBYTES]) {
    assert_bound_2d(&pk.vec, 0, MLKEM_Q);
    polyvec_tobytes(r.sub_mut::<0, MLKEM_POLYVECBYTES>(), pk);
    r[MLKEM_POLYVECBYTES..].copy_from_slice(seed);
    proof! {
        let t = polyvec_ntt_view::<MLKEM_K>(pk.vec@);
        polyvec_view_valid::<MLKEM_K>(pk.vec@);
        byte_encode_12_len(t);
        assert(r@ =~= ByteEncode_12(t) + seed@);
    }
}

/// De-serialize public key from a byte array; approximate inverse of pack_pk.
#[verus_spec(
    ensures
        polyvec_ntt_view(final(pk).vec@)
            == ByteDecode_12::<MLKEM_K>(packedpk@.subrange(0, 384 * MLKEM_K)),
        final(seed)@ == packedpk@.subrange(384 * MLKEM_K, 384 * MLKEM_K + 32),
        polyvec_bound(final(pk).vec@, 0, 4096),
)]
fn unpack_pk(
    pk: &mut Polyvec,
    seed: &mut [u8; MLKEM_SYMBYTES],
    packedpk: &[u8; MLKEM_INDCPA_PUBLICKEYBYTES],
) {
    polyvec_frombytes(pk, packedpk.sub::<0, MLKEM_POLYVECBYTES>());
    seed.copy_from_slice(&packedpk[MLKEM_POLYVECBYTES..]);

    /* NOTE: If a modulus check was conducted on the PK, we know at this
     * point that the coefficients of `pk` are unsigned canonical. The
     * specifications and proofs, however, do _not_ assume this, and instead
     * work with the easily provable bound by MLKEM_UINT12_LIMIT. */
}

/// Serialize the secret key.
#[verus_spec(
    requires
        polyvec_bound(sk.vec@, 0, 3329),
    ensures
        final(r)@ == ByteEncode_12(polyvec_ntt_view::<MLKEM_K>(sk.vec@)),
)]
fn pack_sk(r: &mut [u8; MLKEM_INDCPA_SECRETKEYBYTES], sk: &Polyvec) {
    assert_bound_2d(&sk.vec, 0, MLKEM_Q);
    polyvec_tobytes(r, sk);
}

/// De-serialize the secret key; inverse of pack_sk.
#[verus_spec(
    ensures
        polyvec_ntt_view(final(sk).vec@) == ByteDecode_12::<MLKEM_K>(packedsk@),
        polyvec_bound(final(sk).vec@, 0, 4096),
)]
fn unpack_sk(sk: &mut Polyvec, packedsk: &[u8; MLKEM_INDCPA_SECRETKEYBYTES]) {
    polyvec_frombytes(sk, packedsk);
}

/// Serialize the ciphertext as the concatenation of the compressed and
/// serialized vector of polynomials b and the compressed and serialized
/// polynomial v.
#[verus_spec(
    requires
        polyvec_bound(b.vec@, 0, 3329),
        poly_bound(*v, 0, 3329),
    ensures
        final(r)@ == encode_vector(
            compress_vector(polyvec_view::<MLKEM_K>(b.vec@), MLKEM_DU as nat),
            MLKEM_DU as nat,
        ) + ByteEncode_d(compress_polynomial(poly_view(*v), MLKEM_DV as nat), MLKEM_DV as nat),
)]
fn pack_ciphertext(r: &mut [u8; MLKEM_INDCPA_BYTES], b: &Polyvec, v: &Poly) {
    polyvec_compress_du(r.sub_mut::<0, MLKEM_POLYVECCOMPRESSEDBYTES_DU>(), b);
    poly_compress_dv(
        r.sub_mut::<MLKEM_POLYVECCOMPRESSEDBYTES_DU, MLKEM_POLYCOMPRESSEDBYTES_DV>(),
        v,
    );
    proof! {
        let (du, dv) = (MLKEM_DU as nat, MLKEM_DV as nat);
        assert(r@ =~= encode_vector(compress_vector(polyvec_view::<MLKEM_K>(b.vec@), du), du)
            + ByteEncode_d(compress_polynomial(poly_view(*v), dv), dv));
    }
}

/// De-serialize and decompress ciphertext from a byte array; approximate
/// inverse of pack_ciphertext.
#[verus_spec(
    ensures
        polyvec_view(final(b).vec@) == decompress_vector::<MLKEM_K>(
            decode_vector(
                c@.subrange(0, 32 * (MLKEM_DU * MLKEM_K)),
                MLKEM_DU as nat,
                MLKEM_K as nat,
            ),
            MLKEM_DU as nat,
        ),
        poly_view(*final(v)) == decompress_polynomial(
            ByteDecode_d(
                c@.subrange(
                    32 * (MLKEM_DU * MLKEM_K),
                    32 * (MLKEM_DU * MLKEM_K + MLKEM_DV),
                ),
                MLKEM_DV as nat,
            ),
            MLKEM_DV as nat,
        ),
        polyvec_bound(final(b).vec@, 0, 3329),
        poly_bound(*final(v), 0, 3329),
)]
fn unpack_ciphertext(b: &mut Polyvec, v: &mut Poly, c: &[u8; MLKEM_INDCPA_BYTES]) {
    polyvec_decompress_du(b, c.sub::<0, MLKEM_POLYVECCOMPRESSEDBYTES_DU>());
    poly_decompress_dv(
        v,
        c.sub::<MLKEM_POLYVECCOMPRESSEDBYTES_DU, MLKEM_POLYCOMPRESSEDBYTES_DV>(),
    );
}

/* Helper function to ensure that the polynomial entries in the output
 * of gen_matrix use the standard (bitreversed) ordering of coefficients.
 * No-op unless a native backend with a custom ordering is used. */
#[verus_spec(
    requires
        polyvec_bound(old(v).vec@, 0, 3329),
    ensures
        polyvec_ntt_view::<MLKEM_K>(final(v).vec@) == polyvec_view::<MLKEM_K>(old(v).vec@),
        polyvec_bound(final(v).vec@, 0, 3329),
)]
fn polyvec_permute_bitrev_to_custom(v: &mut Polyvec) {
    if USE_NATIVE_NTT_CUSTOM_ORDER {
        #[verus_spec(
            invariant
                polyvec_bound(v.vec@, 0, 3329),
                forall|k: int| 0 <= k < i ==>
                    poly_ntt_view(#[trigger] v.vec@[k]) == poly_view(old(v).vec@[k]),
                forall|k: int| i <= k < MLKEM_K ==> #[trigger] v.vec@[k] == old(v).vec@[k],
        )]
        for i in 0..MLKEM_K {
            proof_decl! { let ghost before = v.vec@; }
            poly_permute_bitrev_to_custom(&mut v.vec[i].coeffs);
            proof! {
                permute_to_custom_refines(
                    backend::custom_ntt_order(),
                    before[i as int].coeffs@,
                    v.vec@[i as int].coeffs@,
                );
            }
        }
    }
    proof! {
        if !USE_NATIVE_NTT_CUSTOM_ORDER {
            assert forall|k: int| 0 <= k < MLKEM_K implies
                poly_ntt_view(#[trigger] v.vec@[k]) == poly_view(v.vec@[k]) by {
                permute_to_custom_refines(false, v.vec@[k].coeffs@, v.vec@[k].coeffs@);
            }
        }
        assert(polyvec_ntt_view::<MLKEM_K>(v.vec@).polynomials
            =~= polyvec_view::<MLKEM_K>(old(v).vec@).polynomials);
    }
}

#[verus_spec(
    requires
        forall|i: int| 0 <= i < MLKEM_K ==>
            polyvec_bound(#[trigger] old(a).vec@[i].vec@, 0, 3329),
    ensures
        polymat_ntt_view(*final(a)) == polymat_view(*old(a)),
        forall|i: int| 0 <= i < MLKEM_K ==>
            polyvec_bound(#[trigger] final(a).vec@[i].vec@, 0, 3329),
)]
fn polymat_permute_bitrev_to_custom(a: &mut Polymat) {
    #[verus_spec(
        invariant
            forall|k: int| 0 <= k < MLKEM_K ==>
                polyvec_bound(#[trigger] a.vec@[k].vec@, 0, 3329),
            forall|k: int| 0 <= k < i ==> polyvec_ntt_view::<MLKEM_K>(#[trigger] a.vec@[k].vec@)
                == polyvec_view::<MLKEM_K>(old(a).vec@[k].vec@),
            forall|k: int| i <= k < MLKEM_K ==> #[trigger] a.vec@[k] == old(a).vec@[k],
    )]
    for i in 0..MLKEM_K {
        polyvec_permute_bitrev_to_custom(&mut a.vec[i]);
    }
    proof! { assert(polymat_ntt_view(*a).rows =~= polymat_view(*old(a)).rows); }
}

/// The entries `i`, `i + 1`, `i + 2`, `i + 3` of the matrix, counted row by row.
///
/// This replaces the expression `a->vec[i / MLKEM_K].vec[i % MLKEM_K]` of the
/// C code where four entries are needed at once, as the borrow checker does not
/// see that different `i` give different entries.
#[verus_spec(r =>
    requires
        i % 4 == 0,
        i + 4 <= MLKEM_K * MLKEM_K,
    ensures
        polymat_entry(*final(a), i as int) == *final(r.0),
        polymat_entry(*final(a), i + 1) == *final(r.1),
        polymat_entry(*final(a), i + 2) == *final(r.2),
        polymat_entry(*final(a), i + 3) == *final(r.3),
        forall|n: int| 0 <= n < MLKEM_K * MLKEM_K && !(i <= n < i + 4) ==>
            #[trigger] polymat_entry(*final(a), n) == polymat_entry(*old(a), n),
)]
fn polymat_entries_x4(a: &mut Polymat, i: usize) -> (&mut Poly, &mut Poly, &mut Poly, &mut Poly) {
    match &mut a.vec[..] {
        /* MLKEM_K == 2 */
        [row0, row1] => match (&mut row0.vec[..], &mut row1.vec[..]) {
            ([a0, a1], [a2, a3]) => (a0, a1, a2, a3),
            _ => unreachable!(),
        },
        /* MLKEM_K == 3 */
        [row0, row1, row2] => {
            if i == 0 {
                match (&mut row0.vec[..], &mut row1.vec[..]) {
                    ([a0, a1, a2], [a3, _, _]) => (a0, a1, a2, a3),
                    _ => unreachable!(),
                }
            } else {
                match (&mut row1.vec[..], &mut row2.vec[..]) {
                    ([_, a4, a5], [a6, a7, _]) => (a4, a5, a6, a7),
                    _ => unreachable!(),
                }
            }
        }
        /* MLKEM_K == 4 */
        rows => match &mut rows[i / MLKEM_K].vec[..] {
            [a0, a1, a2, a3] => (a0, a1, a2, a3),
            _ => unreachable!(),
        },
    }
}

/// Deterministically generate matrix A (or the transpose of A) from a seed.
/// Entries of the matrix are polynomials that look uniformly random.
/// Performs rejection sampling on output of a XOF.
#[verus_spec(result =>
    requires
        sampling_terminates::<MLKEM_K>(seed@),
    ensures
        result is Ok,
        polymat_ntt_view(*final(a)) == generate_matrix::<MLKEM_K>(seed@, transposed),
        forall|i: int| 0 <= i < MLKEM_K ==>
            polyvec_bound(#[trigger] final(a).vec@[i].vec@, 0, 3329),
)]
pub(crate) fn gen_matrix(
    a: &mut Polymat,
    seed: &[u8; MLKEM_SYMBYTES],
    transposed: bool,
) -> Result<(), Error> {
    let mut seed_ext = Alloc::<[[u8; align_up(MLKEM_SYMBYTES + 2)]; 4]>::new();
    let mut i = 0;

    #[verus_spec(
        invariant
            forall|k: int| 0 <= k < j ==>
                (#[trigger] seed_ext@@[k])@.subrange(0, 32) == seed@,
    )]
    for j in 0..4 {
        seed_ext[j][..MLKEM_SYMBYTES].copy_from_slice(seed);
        proof! { assert(seed_ext@@[j as int]@.subrange(0, 32) =~= seed@); }
    }

    /* Sample 4 matrix entries a time. When using serial FIPS202, sample all
     * entries individually. */
    #[verus_spec(
        invariant
            i % 4 == 0,
            i <= MLKEM_K * MLKEM_K,
            sampling_terminates::<MLKEM_K>(seed@),
            polymat_sampled(*a, seed@, transposed, i as int),
            forall|k: int| 0 <= k < 4 ==>
                (#[trigger] seed_ext@@[k])@.subrange(0, 32) == seed@,
        decreases MLKEM_K * MLKEM_K - i,
    )]
    while !cfg!(mlkem_native_serial_fips202) && i < (MLKEM_K * MLKEM_K / 4) * 4 {
        #[verus_spec(
            invariant
                i + 4 <= MLKEM_K * MLKEM_K,
                forall|k: int| 0 <= k < 4 ==>
                    (#[trigger] seed_ext@@[k])@.subrange(0, 32) == seed@,
                forall|k: int| 0 <= k < j ==> matrix_xof_input::<MLKEM_K>(
                    (#[trigger] seed_ext@@[k])@,
                    seed@,
                    transposed,
                    i + k,
                ),
        )]
        for j in 0..4 {
            /* MLKEM_K <= 4, so the values fit in u8. */
            let x = ((i + j) / MLKEM_K) as u8;
            let y = ((i + j) % MLKEM_K) as u8;
            if transposed {
                seed_ext[j][MLKEM_SYMBYTES] = x;
                seed_ext[j][MLKEM_SYMBYTES + 1] = y;
            } else {
                seed_ext[j][MLKEM_SYMBYTES] = y;
                seed_ext[j][MLKEM_SYMBYTES + 1] = x;
            }
            proof! { assert(seed_ext@@[j as int]@.subrange(0, 32) =~= seed@); }
        }

        proof! {
            assert forall|k: int| 0 <= k < 4 implies {
                let s = (#[trigger] seed_ext@@[k])@;
                &&& SampleNTT_terminates(s.subrange(0, 34))
                &&& generated_entry::<MLKEM_K>(seed@, transposed, i + k)
                    == SampleNTT(s.subrange(0, 34))
            } by {
                generated_entry_definition::<MLKEM_K>(
                    seed_ext@@[k]@, seed@, transposed, i + k,
                );
            }
        }

        let (a0, a1, a2, a3) = polymat_entries_x4(a, i);
        poly_rej_uniform_x4(a0, a1, a2, a3, &seed_ext)?;
        proof! {
            let (s0, s1) = (seed_ext@@[0]@, seed_ext@@[1]@);
            let (s2, s3) = (seed_ext@@[2]@, seed_ext@@[3]@);
            assert forall|n: int| 0 <= n < i + 4 implies {
                &&& poly_view(#[trigger] polymat_entry(*a, n))
                    == generated_entry::<MLKEM_K>(seed@, transposed, n)
                &&& poly_bound(polymat_entry(*a, n), 0, 3329)
            } by {
                assert(n < i || n == i || n == i + 1 || n == i + 2 || n == i + 3);
            }
        }
        i += 4;
    }

    /* For MLKEM_K == 3, sample the last entry individually.
     * With serial FIPS202, sample all entries individually. */
    #[verus_spec(
        invariant
            i <= MLKEM_K * MLKEM_K,
            sampling_terminates::<MLKEM_K>(seed@),
            polymat_sampled(*a, seed@, transposed, i as int),
            seed_ext@@[0]@.subrange(0, 32) == seed@,
        decreases MLKEM_K * MLKEM_K - i,
    )]
    while i < MLKEM_K * MLKEM_K {
        proof_decl! { let ghost before = *a; }
        /* MLKEM_K <= 4, so the values fit in u8. */
        let x = (i / MLKEM_K) as u8;
        let y = (i % MLKEM_K) as u8;

        if transposed {
            seed_ext[0][MLKEM_SYMBYTES] = x;
            seed_ext[0][MLKEM_SYMBYTES + 1] = y;
        } else {
            seed_ext[0][MLKEM_SYMBYTES] = y;
            seed_ext[0][MLKEM_SYMBYTES + 1] = x;
        }
        proof! {
            let s = seed_ext@@[0]@;
            assert(s.subrange(0, 32) =~= seed@);
            generated_entry_definition::<MLKEM_K>(s, seed@, transposed, i as int);
        }

        poly_rej_uniform(
            &mut a.vec[i / MLKEM_K].vec[i % MLKEM_K],
            seed_ext[0].chunk(0),
        )?;
        proof! {
            assert forall|n: int| 0 <= n < MLKEM_K * MLKEM_K && n != i implies
                #[trigger] polymat_entry(*a, n) == polymat_entry(before, n) by {
                lemma_fundamental_div_mod(n, MLKEM_K as int);
                lemma_fundamental_div_mod(i as int, MLKEM_K as int);
            }
        }
        i += 1;
    }

    debug_assert!(i == MLKEM_K * MLKEM_K);

    /*
     * The public matrix is generated in NTT domain. If the native backend
     * uses a custom order in NTT domain, permute A accordingly.
     */
    proof! { polymat_sampled_refines(*a, seed@, transposed); }
    polymat_permute_bitrev_to_custom(a);

    Ok(())
}

/// Compute matrix-vector product in NTT domain, via Montgomery multiplication.
///
/// `a` must be in NTT domain and have coefficients of absolute value < 4096.
/// `v` must be in NTT domain, and `vc` must be its mulcache.
#[verus_spec(
    requires
        forall|i: int| 0 <= i < MLKEM_K ==>
            polyvec_bound(#[trigger] a.vec@[i].vec@, 0, 4096),
        polyvec_mulcache_represents(vc.vec@, v.vec@),
    ensures
        polyvec_ntt_view::<MLKEM_K>(final(out).vec@) == montgomery_decode_vector(
            matrix_vector_multiply(
                polymat_ntt_view(*a),
                polyvec_ntt_view::<MLKEM_K>(v.vec@),
            ),
        ),
)]
fn matvec_mul(out: &mut Polyvec, a: &Polymat, v: &Polyvec, vc: &PolyvecMulcache) {
    #[verus_spec(
        invariant
            forall|k: int| 0 <= k < MLKEM_K ==>
                polyvec_bound(#[trigger] a.vec@[k].vec@, 0, 4096),
            polyvec_mulcache_represents(vc.vec@, v.vec@),
            forall|k: int| 0 <= k < i ==> poly_ntt_view(#[trigger] out.vec@[k])
                == basemul_result(
                    polyvec_ntt_view::<MLKEM_K>(a.vec@[k].vec@),
                    polyvec_ntt_view::<MLKEM_K>(v.vec@),
                ),
    )]
    for i in 0..MLKEM_K {
        polyvec_basemul_acc_montgomery_cached(&mut out.vec[i], &a.vec[i], v, vc);
    }
    proof! {
        assert(polyvec_ntt_view::<MLKEM_K>(out.vec@).polynomials
            =~= montgomery_decode_vector(
            matrix_vector_multiply(polymat_ntt_view(*a), polyvec_ntt_view::<MLKEM_K>(v.vec@)),
        ).polynomials);
    }
}

/// Compute and fill the pv and e polyvec structures needed by
/// keypair_derand(). Uses x4-batched versions of `poly_getnoise` to
/// leverage batched Keccak-f1600.
#[verus_spec(result =>
    ensures
        result is Ok,
        polyvec_view(final(pv).vec@) == sample_noise::<MLKEM_K>(seed@, 0, MLKEM_ETA1 as nat),
        polyvec_abs_bound(final(pv).vec@, MLKEM_ETA1 + 1),
        polyvec_view(final(e).vec@)
            == sample_noise::<MLKEM_K>(seed@, MLKEM_K as nat, MLKEM_ETA1 as nat),
        polyvec_abs_bound(final(e).vec@, MLKEM_ETA1 + 1),
)]
fn keypair_getnoise_eta1(
    pv: &mut Polyvec,
    e: &mut Polyvec,
    seed: &[u8; MLKEM_SYMBYTES],
) -> Result<(), Error> {
    /* The patterns replace `#if MLKEM_K == ...` of the C code. */
    match (&mut pv.vec[..], &mut e.vec[..]) {
        /* MLKEM_K == 2: Fill elements of pv and two elements of e */
        ([pv0, pv1], [e0, e1]) => {
            poly_getnoise_eta1_4x(pv0, pv1, e0, Some(e1), seed, 0, 1, 2, 3)?;
        }
        /* MLKEM_K == 3 */
        ([pv0, pv1, pv2], [e0, e1, e2]) => {
            /*
             * Only the first three output buffers are needed, so we pass None as
             * the fourth parameter, and 0xFF as its dummy nonce.
             */
            poly_getnoise_eta1_4x(pv0, pv1, pv2, None, seed, 0, 1, 2, 0xFF)?;
            /* Same here */
            poly_getnoise_eta1_4x(e0, e1, e2, None, seed, 3, 4, 5, 0xFF)?;
        }
        /* MLKEM_K == 4 */
        ([pv0, pv1, pv2, pv3], [e0, e1, e2, e3]) => {
            poly_getnoise_eta1_4x(pv0, pv1, pv2, Some(pv3), seed, 0, 1, 2, 3)?;
            poly_getnoise_eta1_4x(e0, e1, e2, Some(e3), seed, 4, 5, 6, 7)?;
        }
        _ => unreachable!(),
    }
    proof! {
        assert forall|i: int| 0 <= i < MLKEM_K implies
            noise_sampled(#[trigger] pv.vec@[i], seed@, 0 + i, MLKEM_ETA1 as nat) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
        noise_vector_refines::<MLKEM_K>(pv.vec@, seed@, 0, MLKEM_ETA1 as nat);
        assert forall|i: int| 0 <= i < MLKEM_K implies
            noise_sampled(#[trigger] e.vec@[i], seed@, MLKEM_K as int + i, MLKEM_ETA1 as nat) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
        noise_vector_refines::<MLKEM_K>(e.vec@, seed@, MLKEM_K as nat, MLKEM_ETA1 as nat);
    }
    Ok(())
}

/// Compute and fill the sp, ep, and epp polynomial structures needed by
/// indcpa_enc(). Uses x4-batched versions of `poly_getnoise` to leverage
/// batched Keccak-f1600.
#[verus_spec(result =>
    ensures
        result is Ok,
        polyvec_view(final(sp).vec@) == sample_noise::<MLKEM_K>(coins@, 0, MLKEM_ETA1 as nat),
        polyvec_abs_bound(final(sp).vec@, MLKEM_ETA1 + 1),
        polyvec_view(final(ep).vec@) == sample_noise::<MLKEM_K>(coins@, MLKEM_K as nat, 2),
        polyvec_abs_bound(final(ep).vec@, 3),
        poly_view(*final(epp))
            == SamplePolyCBD_eta(PRF_eta(coins@, (2 * MLKEM_K) as u8, 2), 2),
        poly_abs_bound(*final(epp), 3),
)]
fn enc_getnoise_eta1_eta2(
    sp: &mut Polyvec,
    ep: &mut Polyvec,
    epp: &mut Poly,
    coins: &[u8; MLKEM_SYMBYTES],
) -> Result<(), Error> {
    /* The patterns replace `#if MLKEM_K == ...` of the C code. */
    match (&mut sp.vec[..], &mut ep.vec[..]) {
        /* MLKEM_K == 2 */
        ([sp0, sp1], [ep0, ep1]) => {
            poly_getnoise_eta1122_4x(sp0, sp1, ep0, ep1, coins, 0, 1, 2, 3)?;
            poly_getnoise_eta2(epp, coins, 4)?;
        }
        /* MLKEM_K == 3 */
        ([sp0, sp1, sp2], [ep0, ep1, ep2]) => {
            /*
             * In this call, only the first three output buffers are needed,
             * so we pass None as the fourth parameter, and 0xFF as its dummy nonce.
             */
            poly_getnoise_eta1_4x(sp0, sp1, sp2, None, coins, 0, 1, 2, 0xFF)?;
            /* The fourth output buffer in this call _is_ used. */
            poly_getnoise_eta2_4x(ep0, ep1, ep2, Some(epp), coins, 3, 4, 5, 6)?;
        }
        /* MLKEM_K == 4 */
        ([sp0, sp1, sp2, sp3], [ep0, ep1, ep2, ep3]) => {
            poly_getnoise_eta1_4x(sp0, sp1, sp2, Some(sp3), coins, 0, 1, 2, 3)?;
            poly_getnoise_eta2_4x(ep0, ep1, ep2, Some(ep3), coins, 4, 5, 6, 7)?;
            poly_getnoise_eta2(epp, coins, 8)?;
        }
        _ => unreachable!(),
    }
    proof! {
        assert forall|i: int| 0 <= i < MLKEM_K implies
            noise_sampled(#[trigger] sp.vec@[i], coins@, 0 + i, MLKEM_ETA1 as nat) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
        noise_vector_refines::<MLKEM_K>(sp.vec@, coins@, 0, MLKEM_ETA1 as nat);
        assert forall|i: int| 0 <= i < MLKEM_K implies
            noise_sampled(#[trigger] ep.vec@[i], coins@, MLKEM_K as int + i, 2) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
        noise_vector_refines::<MLKEM_K>(ep.vec@, coins@, MLKEM_K as nat, 2);
    }
    Ok(())
}

/// Generates public and private key for the CPA-secure public-key encryption
/// scheme underlying ML-KEM.
#[verus_spec(result =>
    requires
        sampling_terminates::<MLKEM_K>(keygen_seed::<MLKEM_K>(coins@)),
    ensures
        result is Ok,
        (final(pk)@, final(sk)@) == K_PKE_KeyGen::<MLKEM_K>(coins@, MLKEM_ETA1 as nat),
)]
pub(crate) fn indcpa_keypair_derand(
    pk: &mut [u8; MLKEM_INDCPA_PUBLICKEYBYTES],
    sk: &mut [u8; MLKEM_INDCPA_SECRETKEYBYTES],
    coins: &[u8; MLKEM_SYMBYTES],
) -> Result<(), Error> {
    let mut buf = Alloc::<[u8; 2 * MLKEM_SYMBYTES]>::new();
    let mut coins_with_domain_separator = Alloc::<[u8; MLKEM_SYMBYTES + 1]>::new();
    let mut a = Alloc::<Polymat>::new();
    let mut e = Alloc::<Polyvec>::new();
    let mut pkpv = Alloc::<Polyvec>::new();
    let mut skpv = Alloc::<Polyvec>::new();
    let mut skpv_cache = Alloc::<PolyvecMulcache>::new();

    /* Concatenate coins with MLKEM_K for domain separation of security levels */
    coins_with_domain_separator[..MLKEM_SYMBYTES].copy_from_slice(coins);
    coins_with_domain_separator[MLKEM_SYMBYTES] = MLKEM_K as u8;
    proof! { assert(coins_with_domain_separator@@ =~= coins@ + seq![MLKEM_K as u8]); }

    hash_g(&mut buf, &*coins_with_domain_separator)?;
    let publicseed = buf.sub::<0, MLKEM_SYMBYTES>();
    let noiseseed = buf.sub::<MLKEM_SYMBYTES, MLKEM_SYMBYTES>();

    /*
     * Declassify the public seed.
     * Required to use it in conditional-branches in rejection sampling.
     * This is needed because all output of randombytes is marked as secret
     * (=undefined)
     */
    ct_testing_declassify(publicseed);

    gen_matrix(&mut a, publicseed, false /* no transpose */)?;

    keypair_getnoise_eta1(&mut skpv, &mut e, noiseseed)?;

    polyvec_ntt(&mut skpv);
    polyvec_ntt(&mut e);

    polyvec_mulcache_compute(&mut skpv_cache, &skpv);
    matvec_mul(&mut pkpv, &a, &skpv, &skpv_cache);
    proof! {
        hash_len(coins@ + seq![MLKEM_K as u8]);
        generate_matrix_valid::<MLKEM_K>(publicseed@, false);
        matrix_product_tomont(
            polymat_ntt_view(a@),
            polyvec_ntt_view::<MLKEM_K>(skpv@.vec@),
        );
    }
    polyvec_tomont(&mut pkpv);

    polyvec_add(&mut pkpv, &e);
    polyvec_reduce(&mut pkpv);
    polyvec_reduce(&mut skpv);

    pack_sk(sk, &skpv);
    pack_pk(pk, &pkpv, publicseed);
    proof! { kpke_keygen_definition::<MLKEM_K>(coins@, MLKEM_ETA1 as nat); }

    Ok(())
}

/// Encryption function of the CPA-secure public-key encryption scheme
/// underlying Kyber.
#[verus_spec(result =>
    requires
        sampling_terminates::<MLKEM_K>(ek_seed::<MLKEM_K>(pk@)),
    ensures
        result is Ok,
        final(c)@ == K_PKE_Encrypt::<MLKEM_K>(
            pk@,
            m@,
            coins@,
            MLKEM_ETA1 as nat,
            2,
            MLKEM_DU as nat,
            MLKEM_DV as nat,
        ),
)]
pub(crate) fn indcpa_enc(
    c: &mut [u8; MLKEM_INDCPA_BYTES],
    m: &[u8; MLKEM_INDCPA_MSGBYTES],
    pk: &[u8; MLKEM_INDCPA_PUBLICKEYBYTES],
    coins: &[u8; MLKEM_SYMBYTES],
) -> Result<(), Error> {
    let mut seed = Alloc::<[u8; MLKEM_SYMBYTES]>::new();
    let mut at = Alloc::<Polymat>::new();
    let mut sp = Alloc::<Polyvec>::new();
    let mut pkpv = Alloc::<Polyvec>::new();
    let mut ep = Alloc::<Polyvec>::new();
    let mut b = Alloc::<Polyvec>::new();
    let mut v = Alloc::<Poly>::new();
    let mut k = Alloc::<Poly>::new();
    let mut epp = Alloc::<Poly>::new();
    let mut sp_cache = Alloc::<PolyvecMulcache>::new();

    unpack_pk(&mut pkpv, &mut seed, pk);
    poly_frommsg(&mut k, m);

    /*
     * Declassify the public seed.
     * Required to use it in conditional-branches in rejection sampling.
     * This is needed because in re-encryption the publicseed originated from sk
     * which is marked undefined.
     */
    ct_testing_declassify(&*seed);

    gen_matrix(&mut at, &seed, true /* transpose */)?;

    enc_getnoise_eta1_eta2(&mut sp, &mut ep, &mut epp, coins)?;

    polyvec_ntt(&mut sp);

    polyvec_mulcache_compute(&mut sp_cache, &sp);
    matvec_mul(&mut b, &at, &sp, &sp_cache);
    polyvec_basemul_acc_montgomery_cached(&mut v, &pkpv, &sp, &sp_cache);
    proof! {
        generate_matrix_valid::<MLKEM_K>(seed@@, true);
        matrix_product_invntt(
            polymat_ntt_view(at@),
            polyvec_ntt_view::<MLKEM_K>(sp@.vec@),
        );
        inverse_ntt_tomont_decoded_refines_fips(multiply_ntts_vector(
            polyvec_ntt_view::<MLKEM_K>(pkpv@.vec@),
            polyvec_ntt_view::<MLKEM_K>(sp@.vec@),
        ));
    }

    polyvec_invntt_tomont(&mut b);
    poly_invntt_tomont(&mut v);

    polyvec_add(&mut b, &ep);
    poly_add(&mut v, &epp);
    poly_add(&mut v, &k);

    polyvec_reduce(&mut b);
    poly_reduce(&mut v);

    pack_ciphertext(c, &b, &v);
    proof! {
        kpke_encrypt_definition::<MLKEM_K>(
            pk@, m@, coins@, MLKEM_ETA1 as nat, 2, MLKEM_DU as nat, MLKEM_DV as nat,
        );
    }

    Ok(())
}

/// Decryption function of the CPA-secure public-key encryption scheme
/// underlying Kyber.
#[verus_spec(result =>
    ensures
        result is Ok,
        final(m)@ == K_PKE_Decrypt::<MLKEM_K>(sk@, c@, MLKEM_DU as nat, MLKEM_DV as nat),
)]
pub(crate) fn indcpa_dec(
    m: &mut [u8; MLKEM_INDCPA_MSGBYTES],
    c: &[u8; MLKEM_INDCPA_BYTES],
    sk: &[u8; MLKEM_INDCPA_SECRETKEYBYTES],
) -> Result<(), Error> {
    let mut b = Alloc::<Polyvec>::new();
    let mut skpv = Alloc::<Polyvec>::new();
    let mut v = Alloc::<Poly>::new();
    let mut sb = Alloc::<Poly>::new();
    let mut b_cache = Alloc::<PolyvecMulcache>::new();

    unpack_ciphertext(&mut b, &mut v, c);
    unpack_sk(&mut skpv, sk);

    polyvec_ntt(&mut b);
    polyvec_mulcache_compute(&mut b_cache, &b);
    polyvec_basemul_acc_montgomery_cached(&mut sb, &skpv, &b, &b_cache);
    proof! {
        inverse_ntt_tomont_decoded_refines_fips(multiply_ntts_vector(
            polyvec_ntt_view::<MLKEM_K>(skpv@.vec@),
            polyvec_ntt_view::<MLKEM_K>(b@.vec@),
        ));
    }
    poly_invntt_tomont(&mut sb);

    poly_sub(&mut v, &sb);
    poly_reduce(&mut v);

    poly_tomsg(m, &v);
    proof! {
        kpke_decrypt_definition::<MLKEM_K>(sk@, c@, MLKEM_DU as nat, MLKEM_DV as nat);
    }

    Ok(())
}
