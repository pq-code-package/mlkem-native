// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! SHA3 and SHAKE; mirrors `mlkem/src/fips202/fips202.c`.

/* Based on the CC0 implementation from @[mupq] and the public domain
 * implementation @[supercop, crypto_hash/keccakc512/simple/]
 * by Ronny Van Keer, and the public domain @[tweetfips] implementation. */

use super::keccakf1600::*;
use crate::verify::{Alloc, Zeroize};
use core::convert::Infallible;

pub(crate) const SHAKE128_RATE: usize = 168;
pub(crate) const SHAKE256_RATE: usize = 136;
pub(crate) const SHA3_256_RATE: usize = 136;
pub(crate) const SHA3_512_RATE: usize = 72;

/// Context for the non-incremental SHAKE128 API. Zeroized when dropped, which
/// replaces `mlk_shake128_release`.
#[repr(C, align(32))]
pub(crate) struct Shake128Ctx {
    ctx: [u64; KECCAK_LANES],
}

/// Absorb step of Keccak; non-incremental, starts by zeroeing the state.
/// Must only be called once.
fn keccak_absorb_once(s: &mut [u64; KECCAK_LANES], r: usize, mut m: &[u8], mut p: u8) {
    /* Initialize state */
    for i in 0..25 {
        s[i] = 0;
    }

    while m.len() >= r {
        keccakf1600_xor_bytes(s, &m[..r], 0);
        keccakf1600_permute(s);
        m = &m[r..];
    }

    if !m.is_empty() {
        keccakf1600_xor_bytes(s, m, 0);
    }

    if m.len() == r - 1 {
        p |= 128;
        keccakf1600_xor_bytes(s, &[p], m.len());
    } else {
        keccakf1600_xor_bytes(s, &[p], m.len());
        p = 128;
        keccakf1600_xor_bytes(s, &[p], r - 1);
    }
}

/// Block-level Keccak squeeze. The length of `h` must be a multiple of `r`.
fn keccak_squeezeblocks(mut h: &mut [u8], s: &mut [u64; KECCAK_LANES], r: usize) {
    while h.len() >= r {
        let block;
        (block, h) = h.split_at_mut(r);
        keccakf1600_permute(s);
        keccakf1600_extract_bytes(s, block, 0);
    }
}

/// Keccak squeeze; can be called on byte-level. Must only be called once.
fn keccak_squeeze_once(mut h: &mut [u8], s: &mut [u64; KECCAK_LANES], r: usize) {
    while !h.is_empty() {
        let block;
        keccakf1600_permute(s);

        let len = if h.len() < r { h.len() } else { r };
        (block, h) = h.split_at_mut(len);
        keccakf1600_extract_bytes(s, block, 0);
    }
}

impl Shake128Ctx {
    /// `mlk_shake128_init`
    #[inline(always)]
    pub(crate) fn new() -> Self {
        Self {
            ctx: [0; KECCAK_LANES],
        }
    }
}

impl Drop for Shake128Ctx {
    #[inline(always)]
    fn drop(&mut self) {
        self.ctx.zeroize();
    }
}

pub(crate) fn shake128_absorb_once(
    state: &mut Shake128Ctx,
    input: &[u8],
) -> Result<(), Infallible> {
    keccak_absorb_once(&mut state.ctx, SHAKE128_RATE, input, 0x1F);
    Ok(())
}

pub(crate) fn shake128_squeezeblocks(
    output: &mut [u8],
    state: &mut Shake128Ctx,
) -> Result<(), Infallible> {
    keccak_squeezeblocks(output, &mut state.ctx, SHAKE128_RATE);
    Ok(())
}

/// SHAKE256 with non-incremental API.
pub(crate) fn shake256(output: &mut [u8], input: &[u8]) -> Result<(), Infallible> {
    let mut ctx = Alloc::<[u64; KECCAK_LANES]>::new();
    /* Absorb input */
    keccak_absorb_once(&mut ctx, SHAKE256_RATE, input, 0x1F);
    /* Squeeze output */
    keccak_squeeze_once(output, &mut ctx, SHAKE256_RATE);
    Ok(())
}

/// SHA3-256 with non-incremental API.
pub(crate) fn sha3_256(output: &mut [u8; 32], input: &[u8]) -> Result<(), Infallible> {
    let mut ctx = Alloc::<[u64; KECCAK_LANES]>::new();
    /* Absorb input */
    keccak_absorb_once(&mut ctx, SHA3_256_RATE, input, 0x06);
    /* Squeeze output */
    keccak_squeeze_once(output, &mut ctx, SHA3_256_RATE);
    Ok(())
}

/// SHA3-512 with non-incremental API.
pub(crate) fn sha3_512(output: &mut [u8; 64], input: &[u8]) -> Result<(), Infallible> {
    let mut ctx = Alloc::<[u64; KECCAK_LANES]>::new();
    /* Absorb input */
    keccak_absorb_once(&mut ctx, SHA3_512_RATE, input, 0x06);
    /* Squeeze output */
    keccak_squeeze_once(output, &mut ctx, SHA3_512_RATE);
    Ok(())
}
