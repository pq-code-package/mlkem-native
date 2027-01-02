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

/// Serialize the public key as the concatenation of the serialized vector of
/// polynomials pk and the public seed used to generate the matrix A.
fn pack_pk(r: &mut [u8; MLKEM_INDCPA_PUBLICKEYBYTES], pk: &Polyvec, seed: &[u8; MLKEM_SYMBYTES]) {
    assert_bound_2d(&pk.vec, 0, MLKEM_Q);
    polyvec_tobytes(r.sub_mut::<0, MLKEM_POLYVECBYTES>(), pk);
    r[MLKEM_POLYVECBYTES..].copy_from_slice(seed);
}

/// De-serialize public key from a byte array; approximate inverse of pack_pk.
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
fn pack_sk(r: &mut [u8; MLKEM_INDCPA_SECRETKEYBYTES], sk: &Polyvec) {
    assert_bound_2d(&sk.vec, 0, MLKEM_Q);
    polyvec_tobytes(r, sk);
}

/// De-serialize the secret key; inverse of pack_sk.
fn unpack_sk(sk: &mut Polyvec, packedsk: &[u8; MLKEM_INDCPA_SECRETKEYBYTES]) {
    polyvec_frombytes(sk, packedsk);
}

/// Serialize the ciphertext as the concatenation of the compressed and
/// serialized vector of polynomials b and the compressed and serialized
/// polynomial v.
fn pack_ciphertext(r: &mut [u8; MLKEM_INDCPA_BYTES], b: &Polyvec, v: &Poly) {
    polyvec_compress_du(r.sub_mut::<0, MLKEM_POLYVECCOMPRESSEDBYTES_DU>(), b);
    poly_compress_dv(
        r.sub_mut::<MLKEM_POLYVECCOMPRESSEDBYTES_DU, MLKEM_POLYCOMPRESSEDBYTES_DV>(),
        v,
    );
}

/// De-serialize and decompress ciphertext from a byte array; approximate
/// inverse of pack_ciphertext.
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
fn polyvec_permute_bitrev_to_custom(v: &mut Polyvec) {
    if USE_NATIVE_NTT_CUSTOM_ORDER {
        for i in 0..MLKEM_K {
            poly_permute_bitrev_to_custom(&mut v.vec[i].coeffs);
        }
    }
}

fn polymat_permute_bitrev_to_custom(a: &mut Polymat) {
    for i in 0..MLKEM_K {
        polyvec_permute_bitrev_to_custom(&mut a.vec[i]);
    }
}

/// The entries `i`, `i + 1`, `i + 2`, `i + 3` of the matrix, counted row by row.
///
/// This replaces the expression `a->vec[i / MLKEM_K].vec[i % MLKEM_K]` of the
/// C code where four entries are needed at once, as the borrow checker does not
/// see that different `i` give different entries.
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
pub(crate) fn gen_matrix(
    a: &mut Polymat,
    seed: &[u8; MLKEM_SYMBYTES],
    transposed: bool,
) -> Result<(), Error> {
    let mut seed_ext = Alloc::<[[u8; align_up(MLKEM_SYMBYTES + 2)]; 4]>::new();
    let mut i = 0;

    for j in 0..4 {
        seed_ext[j][..MLKEM_SYMBYTES].copy_from_slice(seed);
    }

    /* Sample 4 matrix entries a time. When using serial FIPS202, sample all
     * entries individually. */
    while !cfg!(mlkem_native_serial_fips202) && i < (MLKEM_K * MLKEM_K / 4) * 4 {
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
        }

        let (a0, a1, a2, a3) = polymat_entries_x4(a, i);
        poly_rej_uniform_x4(a0, a1, a2, a3, &seed_ext)?;
        i += 4;
    }

    /* For MLKEM_K == 3, sample the last entry individually.
     * With serial FIPS202, sample all entries individually. */
    while i < MLKEM_K * MLKEM_K {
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

        poly_rej_uniform(
            &mut a.vec[i / MLKEM_K].vec[i % MLKEM_K],
            seed_ext[0].chunk(0),
        )?;
        i += 1;
    }

    debug_assert!(i == MLKEM_K * MLKEM_K);

    /*
     * The public matrix is generated in NTT domain. If the native backend
     * uses a custom order in NTT domain, permute A accordingly.
     */
    polymat_permute_bitrev_to_custom(a);

    Ok(())
}

/// Compute matrix-vector product in NTT domain, via Montgomery multiplication.
///
/// `a` must be in NTT domain and have coefficients of absolute value < 4096.
/// `v` must be in NTT domain, and `vc` must be its mulcache.
fn matvec_mul(out: &mut Polyvec, a: &Polymat, v: &Polyvec, vc: &PolyvecMulcache) {
    for i in 0..MLKEM_K {
        polyvec_basemul_acc_montgomery_cached(&mut out.vec[i], &a.vec[i], v, vc);
    }
}

/// Compute and fill the pv and e polyvec structures needed by
/// keypair_derand(). Uses x4-batched versions of `poly_getnoise` to
/// leverage batched Keccak-f1600.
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
    Ok(())
}

/// Compute and fill the sp, ep, and epp polynomial structures needed by
/// indcpa_enc(). Uses x4-batched versions of `poly_getnoise` to leverage
/// batched Keccak-f1600.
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
    Ok(())
}

/// Generates public and private key for the CPA-secure public-key encryption
/// scheme underlying ML-KEM.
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
    polyvec_tomont(&mut pkpv);

    polyvec_add(&mut pkpv, &e);
    polyvec_reduce(&mut pkpv);
    polyvec_reduce(&mut skpv);

    pack_sk(sk, &skpv);
    pack_pk(pk, &pkpv, publicseed);

    Ok(())
}

/// Encryption function of the CPA-secure public-key encryption scheme
/// underlying Kyber.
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

    polyvec_invntt_tomont(&mut b);
    poly_invntt_tomont(&mut v);

    polyvec_add(&mut b, &ep);
    poly_add(&mut v, &epp);
    poly_add(&mut v, &k);

    polyvec_reduce(&mut b);
    poly_reduce(&mut v);

    pack_ciphertext(c, &b, &v);

    Ok(())
}

/// Decryption function of the CPA-secure public-key encryption scheme
/// underlying Kyber.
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
    poly_invntt_tomont(&mut sb);

    poly_sub(&mut v, &sb);
    poly_reduce(&mut v);

    poly_tomsg(m, &v);

    Ok(())
}
