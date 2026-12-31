// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Four-fold batched SHAKE; mirrors `mlkem/src/fips202/fips202x4.c`.

use super::fips202::{SHAKE128_RATE, SHAKE256_RATE};
use super::keccakf1600::*;
use crate::verify::{Alloc, Zeroize};
use core::convert::Infallible;

/// Context for the non-incremental four-fold batched SHAKE API. Zeroized when
/// dropped, which replaces `mlk_shake128x4_release`.
#[repr(C, align(32))]
pub(crate) struct Shake128x4Ctx {
    ctx: [[u64; KECCAK_LANES]; KECCAK_WAY],
}

type Shake256x4Ctx = Shake128x4Ctx;

/// The inputs must have the same length.
#[allow(clippy::too_many_arguments)]
fn keccak_absorb_once_x4(
    s: &mut [[u64; KECCAK_LANES]; KECCAK_WAY],
    r: usize,
    mut in0: &[u8],
    mut in1: &[u8],
    mut in2: &[u8],
    mut in3: &[u8],
    mut p: u8,
) {
    let mut inlen = in0.len();

    while inlen >= r {
        keccakf1600x4_xor_bytes(s, &in0[..r], &in1[..r], &in2[..r], &in3[..r], 0);
        keccakf1600x4_permute(s);

        in0 = &in0[r..];
        in1 = &in1[r..];
        in2 = &in2[r..];
        in3 = &in3[r..];
        inlen -= r;
    }

    if inlen > 0 {
        keccakf1600x4_xor_bytes(s, in0, in1, in2, in3, 0);
    }

    if inlen == r - 1 {
        p |= 128;
        keccakf1600x4_xor_bytes(s, &[p], &[p], &[p], &[p], inlen);
    } else {
        keccakf1600x4_xor_bytes(s, &[p], &[p], &[p], &[p], inlen);
        p = 128;
        keccakf1600x4_xor_bytes(s, &[p], &[p], &[p], &[p], r - 1);
    }
}

/// The outputs must have the same length, a multiple of `r`.
fn keccak_squeezeblocks_x4(
    out0: &mut [u8],
    out1: &mut [u8],
    out2: &mut [u8],
    out3: &mut [u8],
    s: &mut [[u64; KECCAK_LANES]; KECCAK_WAY],
    r: usize,
) {
    let mut nblocks = out0.len() / r;
    let mut current_offset = 0;
    while nblocks > 0 {
        keccakf1600x4_permute(s);
        keccakf1600x4_extract_bytes(
            s,
            &mut out0[current_offset..current_offset + r],
            &mut out1[current_offset..current_offset + r],
            &mut out2[current_offset..current_offset + r],
            &mut out3[current_offset..current_offset + r],
            0,
        );
        current_offset += r;
        nblocks -= 1;
    }
}

impl Shake128x4Ctx {
    /// `mlk_shake128x4_init`
    #[inline(always)]
    pub(crate) fn new() -> Self {
        Self {
            ctx: [[0; KECCAK_LANES]; KECCAK_WAY],
        }
    }
}

impl Drop for Shake128x4Ctx {
    #[inline(always)]
    fn drop(&mut self) {
        self.ctx.zeroize();
    }
}

pub(crate) fn shake128x4_absorb_once(
    state: &mut Shake128x4Ctx,
    in0: &[u8],
    in1: &[u8],
    in2: &[u8],
    in3: &[u8],
) -> Result<(), Infallible> {
    state.ctx = [[0; KECCAK_LANES]; KECCAK_WAY];
    keccak_absorb_once_x4(&mut state.ctx, SHAKE128_RATE, in0, in1, in2, in3, 0x1F);
    Ok(())
}

pub(crate) fn shake128x4_squeezeblocks(
    out0: &mut [u8],
    out1: &mut [u8],
    out2: &mut [u8],
    out3: &mut [u8],
    state: &mut Shake128x4Ctx,
) -> Result<(), Infallible> {
    keccak_squeezeblocks_x4(out0, out1, out2, out3, &mut state.ctx, SHAKE128_RATE);
    Ok(())
}

fn shake256x4_absorb_once(
    state: &mut Shake256x4Ctx,
    in0: &[u8],
    in1: &[u8],
    in2: &[u8],
    in3: &[u8],
) {
    state.ctx = [[0; KECCAK_LANES]; KECCAK_WAY];
    keccak_absorb_once_x4(&mut state.ctx, SHAKE256_RATE, in0, in1, in2, in3, 0x1F);
}

fn shake256x4_squeezeblocks(
    out0: &mut [u8],
    out1: &mut [u8],
    out2: &mut [u8],
    out3: &mut [u8],
    state: &mut Shake256x4Ctx,
) {
    keccak_squeezeblocks_x4(out0, out1, out2, out3, &mut state.ctx, SHAKE256_RATE);
}

/// Four-fold batched SHAKE256. The inputs must have the same length, and so
/// must the outputs.
#[allow(clippy::too_many_arguments)]
pub(crate) fn shake256x4(
    out0: &mut [u8],
    out1: &mut [u8],
    out2: &mut [u8],
    out3: &mut [u8],
    in0: &[u8],
    in1: &[u8],
    in2: &[u8],
    in3: &[u8],
) -> Result<(), Infallible> {
    let mut statex = Shake256x4Ctx::new();
    let nblocks = out0.len() / SHAKE256_RATE;
    let mut tmp = Alloc::<[[u8; SHAKE256_RATE]; KECCAK_WAY]>::new();

    shake256x4_absorb_once(&mut statex, in0, in1, in2, in3);
    let (out0, last0) = out0.split_at_mut(nblocks * SHAKE256_RATE);
    let (out1, last1) = out1.split_at_mut(nblocks * SHAKE256_RATE);
    let (out2, last2) = out2.split_at_mut(nblocks * SHAKE256_RATE);
    let (out3, last3) = out3.split_at_mut(nblocks * SHAKE256_RATE);
    shake256x4_squeezeblocks(out0, out1, out2, out3, &mut statex);

    let outlen = last0.len();
    if outlen != 0 {
        let [tmp0, tmp1, tmp2, tmp3] = &mut *tmp;
        shake256x4_squeezeblocks(tmp0, tmp1, tmp2, tmp3, &mut statex);
        last0.copy_from_slice(&tmp0[..outlen]);
        last1.copy_from_slice(&tmp1[..outlen]);
        last2.copy_from_slice(&tmp2[..outlen]);
        last3.copy_from_slice(&tmp3[..outlen]);
    }
    Ok(())
}
