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
#[cfg(verus_only)]
use crate::{
    lemmas::{cbd::*, rejection::*, sponge::*, views::*},
    specs::fips203::sampling::*,
};
#[cfg(verus_only)]
use vstd::prelude::*;

#[verus_spec(result =>
    requires
        offset <= target == 256,
        buf@.len() <= 4096,
        canonical(accepted(old(r)@, offset as nat)),
    ensures
        result <= target,
        accepted(final(r)@, result as nat)
            == accept(accepted(old(r)@, offset as nat), buf@, buf@.len() / 3),
        canonical(accepted(final(r)@, result as nat)),
)]
pub(crate) fn rej_uniform_c(
    r: &mut [i16; MLKEM_N],
    target: usize,
    offset: usize,
    buf: &[u8],
) -> usize {
    proof! { canonical_coefficients(r@, offset as nat); }
    assert_bound(&r[..offset], 0, MLKEM_Q);

    let mut ctr = offset;
    let mut pos = 0;
    #[verus_spec(
        invariant
            ctr <= target == 256,
            pos % 3 == 0,
            pos <= buf@.len() <= 4096,
            accepted(r@, ctr as nat)
                == accept(accepted(old(r)@, offset as nat), buf@, (pos / 3) as nat),
        decreases buf@.len() - pos,
    )]
    while ctr < target && pos + 3 <= buf.len() {
        let val0 = ((u16::from(buf[pos]) | (u16::from(buf[pos + 1]) << 8)) & 0xFFF) as i16;
        let val1 =
            (((u16::from(buf[pos + 1]) >> 4) | (u16::from(buf[pos + 2]) << 4)) & 0xFFF) as i16;
        proof! { rej_uniform_candidates(buf@, pos as int, val0, val1); }
        proof_decl! { let ghost (before, old_ctr) = (r@, ctr); }
        pos += 3;

        if i32::from(val0) < MLKEM_Q {
            r[ctr] = val0;
            ctr += 1;
        }
        if ctr < target && i32::from(val1) < MLKEM_Q {
            r[ctr] = val1;
            ctr += 1;
        }
        proof! {
            rej_uniform_c_step(
                accepted(old(r)@, offset as nat), buf@, pos - 3, val0, val1,
                before, old_ctr as nat, r@, ctr as nat,
            );
        }
    }

    proof! {
        let a = accepted(old(r)@, offset as nat);
        rej_uniform_c_finish(a, buf@, pos as int);
        accept_canonical(a, buf@, buf@.len() / 3);
        canonical_coefficients(r@, ctr as nat);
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
#[verus_spec(result =>
    requires
        offset <= target == 256,
        buf@.len() <= 4096,
        canonical(accepted(old(r)@, offset as nat)),
    ensures
        result <= target,
        accepted(final(r)@, result as nat)
            == accept(accepted(old(r)@, offset as nat), buf@, buf@.len() / 3),
        canonical(accepted(final(r)@, result as nat)),
)]
fn rej_uniform(r: &mut [i16; MLKEM_N], target: usize, offset: usize, buf: &[u8]) -> usize {
    if offset == 0 {
        if let Some(res) = rej_uniform_native(r, target, buf) {
            proof! {
                assert(accepted(old(r)@, 0) =~= seq![]);
                rej_uniform_native_refines(buf@, r@, res);
                accept_canonical(seq![], buf@, buf@.len() / 3);
                canonical_coefficients(r@, res as nat);
            }
            assert_bound(&r[..res], 0, MLKEM_Q);
            return res;
        }
    }

    rej_uniform_c(r, target, offset, buf)
}

#[cfg(verus_only)]
verus! {

broadcast use crate::lemmas::rejection::mul_by_shifted_one;

/// To be called where Verus needs the value of the constant
proof fn gen_matrix_nblocks()
    ensures
        MLKEM_GEN_MATRIX_NBLOCKS == 3,
{
    assert(MLKEM_GEN_MATRIX_NBLOCKS == 3) by (compute_only);
}

} // verus!

#[verus_verify]
const MLKEM_GEN_MATRIX_NBLOCKS: usize =
    (12 * MLKEM_N / 8 * (1 << 12) / MLKEM_Q as usize + XOF_RATE) / XOF_RATE;

/// Generate four polynomials using rejection sampling on (pseudo-)uniformly
/// random bytes sampled from a seed.
#[verus_spec(result =>
    requires
        forall|i: int| 0 <= i < 4 ==>
            SampleNTT_terminates(#[trigger] seed@[i]@.subrange(0, 34)),
    ensures
        result is Ok,
        poly_view(*final(vec0)) == SampleNTT(seed@[0]@.subrange(0, 34)),
        poly_view(*final(vec1)) == SampleNTT(seed@[1]@.subrange(0, 34)),
        poly_view(*final(vec2)) == SampleNTT(seed@[2]@.subrange(0, 34)),
        poly_view(*final(vec3)) == SampleNTT(seed@[3]@.subrange(0, 34)),
        poly_bound(*final(vec0), 0, 3329),
        poly_bound(*final(vec1), 0, 3329),
        poly_bound(*final(vec2), 0, 3329),
        poly_bound(*final(vec3), 0, 3329),
)]
pub(crate) fn poly_rej_uniform_x4(
    vec0: &mut Poly,
    vec1: &mut Poly,
    vec2: &mut Poly,
    vec3: &mut Poly,
    seed: &[[u8; align_up(MLKEM_SYMBYTES + 2)]; 4],
) -> Result<(), Error> {
    proof! { gen_matrix_nblocks(); }
    /* Temporary buffers for XOF output before rejection sampling */
    let mut buf = Alloc::<[[u8; align_up(MLKEM_GEN_MATRIX_NBLOCKS * XOF_RATE)]; 4]>::new();

    /* Tracks the number of coefficients we have already sampled */
    let mut ctr = [0; 4];
    let mut statex = XofX4Ctx::new();

    xof_x4_absorb(&mut statex, seed, MLKEM_SYMBYTES + 2)?;

    proof_decl! {
        let ghost ctx = statex@;
        let ghost (r0, r1, r2, r3) = (vec0.coeffs@, vec1.coeffs@, vec2.coeffs@, vec3.coeffs@);
        let ghost old_buf = buf@@;
        let ghost B = Seq::new(4, |i: int| seed@[i]@.subrange(0, 34));
    }
    proof! {
        rej_init(B[0], r0);
        rej_init(B[1], r1);
        rej_init(B[2], r2);
        rej_init(B[3], r3);
    }

    /*
     * Initially, squeeze heuristic number of MLKEM_GEN_MATRIX_NBLOCKS.
     * This should generate the matrix entries with high probability.
     */
    xof_x4_squeezeblocks(&mut buf, MLKEM_GEN_MATRIX_NBLOCKS, &mut statex)?;
    proof! {
        assert forall|i: int| 0 <= i < 4 implies #[trigger] buf@@[i]@.subrange(0, 504)
            == keccak_squeeze_blocks(ctx[i], 168, 3) by {
            keccak_absorb_once_len(B[i], 168, 0x1f);
            squeezed_prefix(ctx[i], 3, old_buf[i]@.subrange(504, 512));
        }
    }
    let mut buflen = MLKEM_GEN_MATRIX_NBLOCKS * XOF_RATE;
    ctr[0] = rej_uniform(&mut vec0.coeffs, MLKEM_N, 0, &buf[0][..buflen]);
    ctr[1] = rej_uniform(&mut vec1.coeffs, MLKEM_N, 0, &buf[1][..buflen]);
    ctr[2] = rej_uniform(&mut vec2.coeffs, MLKEM_N, 0, &buf[2][..buflen]);
    ctr[3] = rej_uniform(&mut vec3.coeffs, MLKEM_N, 0, &buf[3][..buflen]);
    proof_decl! {
        let ghost mut blocks = 3nat;
        let ghost limit = sample_ntt_limit(B[0]) + sample_ntt_limit(B[1])
            + sample_ntt_limit(B[2]) + sample_ntt_limit(B[3]);
    }
    proof! {
        rej_next(
            B[0], ctx[0], statex@[0], 0, 3, r0, 0,
            buf@@[0]@.subrange(0, 504), vec0.coeffs@, ctr@[0] as nat,
        );
        rej_next(
            B[1], ctx[1], statex@[1], 0, 3, r1, 0,
            buf@@[1]@.subrange(0, 504), vec1.coeffs@, ctr@[1] as nat,
        );
        rej_next(
            B[2], ctx[2], statex@[2], 0, 3, r2, 0,
            buf@@[2]@.subrange(0, 504), vec2.coeffs@, ctr@[2] as nat,
        );
        rej_next(
            B[3], ctx[3], statex@[3], 0, 3, r3, 0,
            buf@@[3]@.subrange(0, 504), vec3.coeffs@, ctr@[3] as nat,
        );
    }

    /*
     * So long as not all matrix entries have been generated, squeeze
     * one more block a time until we're done.
     */
    buflen = XOF_RATE;
    #[verus_spec(
        invariant
            buflen == 168,
            B == Seq::new(4, |i: int| seed@[i]@.subrange(0, 34)),
            limit == sample_ntt_limit(B[0]) + sample_ntt_limit(B[1])
                + sample_ntt_limit(B[2]) + sample_ntt_limit(B[3]),
            forall|i: int| 0 <= i < 4 ==>
                SampleNTT_terminates(#[trigger] seed@[i]@.subrange(0, 34)),
            rej_state(B[0], statex@[0], blocks, vec0.coeffs@, ctr@[0] as nat),
            rej_state(B[1], statex@[1], blocks, vec1.coeffs@, ctr@[1] as nat),
            rej_state(B[2], statex@[2], blocks, vec2.coeffs@, ctr@[2] as nat),
            rej_state(B[3], statex@[3], blocks, vec3.coeffs@, ctr@[3] as nat),
        decreases limit - blocks,
    )]
    while ctr[0] < MLKEM_N || ctr[1] < MLKEM_N || ctr[2] < MLKEM_N || ctr[3] < MLKEM_N {
        proof! {
            rej_state_bound(B[0], statex@[0], blocks, vec0.coeffs@, ctr@[0] as nat);
            rej_state_bound(B[1], statex@[1], blocks, vec1.coeffs@, ctr@[1] as nat);
            rej_state_bound(B[2], statex@[2], blocks, vec2.coeffs@, ctr@[2] as nat);
            rej_state_bound(B[3], statex@[3], blocks, vec3.coeffs@, ctr@[3] as nat);
        }
        proof_decl! {
            let ghost (ctx, old_ctr) = (statex@, ctr@);
            let ghost (r0, r1, r2, r3) = (vec0.coeffs@, vec1.coeffs@, vec2.coeffs@, vec3.coeffs@);
            let ghost old_buf = buf@@;
        }
        xof_x4_squeezeblocks(&mut buf, 1, &mut statex)?;
        proof! {
            assert forall|i: int| 0 <= i < 4 implies #[trigger] buf@@[i]@.subrange(0, 168)
                == keccak_squeeze_blocks(ctx[i], 168, 1) by {
                squeezed_prefix(ctx[i], 1, old_buf[i]@.subrange(168, 512));
            }
        }
        ctr[0] = rej_uniform(&mut vec0.coeffs, MLKEM_N, ctr[0], &buf[0][..buflen]);
        ctr[1] = rej_uniform(&mut vec1.coeffs, MLKEM_N, ctr[1], &buf[1][..buflen]);
        ctr[2] = rej_uniform(&mut vec2.coeffs, MLKEM_N, ctr[2], &buf[2][..buflen]);
        ctr[3] = rej_uniform(&mut vec3.coeffs, MLKEM_N, ctr[3], &buf[3][..buflen]);
        proof! {
            rej_next(
                B[0], ctx[0], statex@[0], blocks, 1, r0, old_ctr[0] as nat,
                buf@@[0]@.subrange(0, 168), vec0.coeffs@, ctr@[0] as nat,
            );
            rej_next(
                B[1], ctx[1], statex@[1], blocks, 1, r1, old_ctr[1] as nat,
                buf@@[1]@.subrange(0, 168), vec1.coeffs@, ctr@[1] as nat,
            );
            rej_next(
                B[2], ctx[2], statex@[2], blocks, 1, r2, old_ctr[2] as nat,
                buf@@[2]@.subrange(0, 168), vec2.coeffs@, ctr@[2] as nat,
            );
            rej_next(
                B[3], ctx[3], statex@[3], blocks, 1, r3, old_ctr[3] as nat,
                buf@@[3]@.subrange(0, 168), vec3.coeffs@, ctr@[3] as nat,
            );
            blocks = blocks + 1;
        }
    }
    proof! {
        rej_finish(B[0], statex@[0], blocks, vec0.coeffs@, ctr@[0] as nat);
        rej_finish(B[1], statex@[1], blocks, vec1.coeffs@, ctr@[1] as nat);
        rej_finish(B[2], statex@[2], blocks, vec2.coeffs@, ctr@[2] as nat);
        rej_finish(B[3], statex@[3], blocks, vec3.coeffs@, ctr@[3] as nat);
    }

    Ok(())
}

/// Generate polynomial using rejection sampling on (pseudo-)uniformly random
/// bytes sampled from a seed.
#[verus_spec(result =>
    requires
        SampleNTT_terminates(seed@),
    ensures
        result is Ok,
        poly_view(*final(entry)) == SampleNTT(seed@),
        poly_bound(*final(entry), 0, 3329),
)]
pub(crate) fn poly_rej_uniform(
    entry: &mut Poly,
    seed: &[u8; MLKEM_SYMBYTES + 2],
) -> Result<(), Error> {
    proof! { gen_matrix_nblocks(); }
    let mut state = XofCtx::new();
    let mut buf = Alloc::<[u8; MLKEM_GEN_MATRIX_NBLOCKS * XOF_RATE]>::new();

    xof_absorb(&mut state, seed)?;

    proof_decl! {
        let ghost ctx = state@;
        let ghost r = entry.coeffs@;
    }
    proof! { rej_init(seed@, r); }

    /* Initially, squeeze + sample heuristic number of MLKEM_GEN_MATRIX_NBLOCKS.
     */
    /* This should generate the matrix entry with high probability. */
    xof_squeezeblocks(&mut *buf, &mut state)?;
    let mut buflen = MLKEM_GEN_MATRIX_NBLOCKS * XOF_RATE;
    let mut ctr = rej_uniform(&mut entry.coeffs, MLKEM_N, 0, &buf[..buflen]);
    proof_decl! {
        let ghost mut blocks = 3nat;
    }
    proof! {
        assert(buf@@.subrange(0, 504) =~= buf@@);
        rej_next(seed@, ctx, state@, 0, 3, r, 0, buf@@, entry.coeffs@, ctr as nat);
    }

    /* Squeeze + sample one more block a time until we're done */
    buflen = XOF_RATE;
    #[verus_spec(
        invariant
            buflen == 168,
            SampleNTT_terminates(seed@),
            rej_state(seed@, state@, blocks, entry.coeffs@, ctr as nat),
        decreases sample_ntt_limit(seed@) - blocks,
    )]
    while ctr < MLKEM_N {
        proof! {
            rej_state_bound(seed@, state@, blocks, entry.coeffs@, ctr as nat);
        }
        proof_decl! {
            let ghost (ctx, old_ctr, r) = (state@, ctr, entry.coeffs@);
        }
        xof_squeezeblocks(&mut buf[..buflen], &mut state)?;
        ctr = rej_uniform(&mut entry.coeffs, MLKEM_N, ctr, &buf[..buflen]);
        proof! {
            rej_next(
                seed@, ctx, state@, blocks, 1, r, old_ctr as nat,
                buf@@.subrange(0, 168), entry.coeffs@, ctr as nat,
            );
            blocks = blocks + 1;
        }
    }
    proof! { rej_finish(seed@, state@, blocks, entry.coeffs@, ctr as nat); }

    Ok(())
}

/// Load 4 bytes into a 32-bit integer in little-endian order.
#[inline]
#[verus_spec(r =>
    ensures
        r == load32_little_endian(x@),
)]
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
#[verus_spec(
    ensures
        poly_view(*final(r)) == SamplePolyCBD_eta(buf@, 2),
        poly_abs_bound(*final(r), 3),
)]
pub(crate) fn poly_cbd2(r: &mut Poly, buf: &[u8; 2 * MLKEM_N / 4]) {
        #[verus_spec(
        invariant
            cbd_progress(r.coeffs@, buf@, 2, 8 * i),
    )]
    for i in 0..MLKEM_N / 8 {
        let t = load32_littleendian(buf.chunk(i));
        proof! { cbd2_sums(t); }
        let mut d = t & 0x55555555;
        d += (t >> 1) & 0x55555555;

        #[verus_spec(
            invariant
                i < 32,
                t == load32_little_endian(buf@.subrange(i * 4, i * 4 + 4)),
                d == (t & 0x55555555) + ((t >> 1) & 0x55555555),
                cbd_progress(r.coeffs@, buf@, 2, 8 * i + j),
        )]
        for j in 0..8 {
            let a = ((d >> (4 * j)) & 0x3) as i16;
            let b = ((d >> (4 * j + 2)) & 0x3) as i16;
            proof! { cbd2_digits(d, j as u32); }
            proof_decl! { let ghost before = r.coeffs@; }
            r.coeffs[8 * i + j] = a - b;
            proof! {
                cbd2_step(before, r.coeffs@, buf@, i as int, j as u32, t, d, a, b);
            }
        }
    }
    proof! { cbd_refines(r.coeffs@, buf@, 2); }
}

/// Load 3 bytes into a 32-bit integer in little-endian order. This function is
/// only needed for ML-KEM-512.
#[inline]
#[verus_spec(r =>
    ensures
        r == load24_little_endian(x@),
)]
fn load24_littleendian(x: &[u8; 3]) -> u32 {
    let mut r = u32::from(x[0]);
    r |= u32::from(x[1]) << 8;
    r |= u32::from(x[2]) << 16;
    r
}

/// Given an array of uniformly random bytes, compute a polynomial with
/// coefficients distributed according to a centered binomial distribution
/// with parameter eta=3. This function is only needed for ML-KEM-512.
#[verus_spec(
    ensures
        poly_view(*final(r)) == SamplePolyCBD_eta(buf@, 3),
        poly_abs_bound(*final(r), 4),
)]
pub(crate) fn poly_cbd3(r: &mut Poly, buf: &[u8; 3 * MLKEM_N / 4]) {
        #[verus_spec(
        invariant
            cbd_progress(r.coeffs@, buf@, 3, 4 * i),
    )]
    for i in 0..MLKEM_N / 4 {
        let t = load24_littleendian(buf.chunk(i));
        proof! { cbd3_sums(t); }
        let mut d = t & 0x00249249;
        d += (t >> 1) & 0x00249249;
        d += (t >> 2) & 0x00249249;

        #[verus_spec(
            invariant
                i < 64,
                t == load24_little_endian(buf@.subrange(i * 3, i * 3 + 3)),
                d == (t & 0x249249) + ((t >> 1) & 0x249249) + ((t >> 2) & 0x249249),
                cbd_progress(r.coeffs@, buf@, 3, 4 * i + j),
        )]
        for j in 0..4 {
            let a = ((d >> (6 * j)) & 0x7) as i16;
            let b = ((d >> (6 * j + 3)) & 0x7) as i16;
            proof! { cbd3_digits(d, j as u32); }
            proof_decl! { let ghost before = r.coeffs@; }
            r.coeffs[4 * i + j] = a - b;
            proof! {
                cbd3_step(before, r.coeffs@, buf@, i as int, j as u32, t, d, a, b);
            }
        }
    }
    proof! { cbd_refines(r.coeffs@, buf@, 3); }
}
