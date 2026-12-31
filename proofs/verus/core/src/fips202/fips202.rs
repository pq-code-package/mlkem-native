// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! SHA3 and SHAKE; mirrors `mlkem/src/fips202/fips202.c`.

/* Based on the CC0 implementation from @[mupq] and the public domain
 * implementation @[supercop, crypto_hash/keccakc512/simple/]
 * by Ronny Van Keer, and the public domain @[tweetfips] implementation. */

use super::keccakf1600::*;
use crate::verify::{Alloc, Zeroize};
use core::convert::Infallible;
#[cfg(verus_only)]
use crate::lemmas::keccak_bytes::*;
#[cfg(verus_only)]
use crate::specs::fips202 as spec;
#[cfg(verus_only)]
use crate::specs::fips202::keccak as kspec;
#[cfg(verus_only)]
use vstd::prelude::*;

#[verus_verify]
pub(crate) const SHAKE128_RATE: usize = 168;
#[verus_verify]
pub(crate) const SHAKE256_RATE: usize = 136;
#[verus_verify]
pub(crate) const SHA3_256_RATE: usize = 136;
#[verus_verify]
pub(crate) const SHA3_512_RATE: usize = 72;

/// Context for the non-incremental SHAKE128 API. Zeroized when dropped, which
/// replaces `mlk_shake128_release`.
#[verus_verify]
#[repr(C, align(32))]
pub(crate) struct Shake128Ctx {
    ctx: [u64; KECCAK_LANES],
}

#[cfg(verus_only)]
verus! {

impl View for Shake128Ctx {
    type V = Seq<u64>;

    closed spec fn view(&self) -> Seq<u64> {
        self.ctx@
    }
}

} // verus!

/// Absorb step of Keccak; non-incremental, starts by zeroeing the state.
/// Must only be called once.
#[verus_spec(
    requires
        0 < r <= 200,
    ensures
        final(s)@ == kspec::keccak_absorb_once(m@, r as nat, p),
)]
fn keccak_absorb_once(s: &mut [u64; KECCAK_LANES], r: usize, mut m: &[u8], mut p: u8) {
    proof_decl! {
        let ghost input = m@;
        let ghost suffix = p;
        let ghost mut blocks = 0nat;
    }
    /* Initialize state */
    #[verus_spec(
        invariant
            forall|j: int| 0 <= j < i ==> #[trigger] s@[j] == 0,
    )]
    for i in 0..25 {
        s[i] = 0;
    }
    proof! {
        absorb_progress_init(m@, s@, r as nat);
    }

    #[verus_spec(
        invariant
            0 < r <= 200,
            absorb_progress(input, m@, s@, r as nat, blocks),
        decreases m@.len(),
    )]
    while m.len() >= r {
        proof! {
            absorb_progress_step(input, m@, s@, r as nat, blocks);
        }
        keccakf1600_xor_bytes(s, &m[..r], 0);
        keccakf1600_permute(s);
        m = &m[r..];
        proof! {
            blocks = blocks + 1;
        }
    }
    proof! {
        absorb_progress_done(input, m@, s@, r as nat, suffix, blocks);
    }

    if !m.is_empty() {
        keccakf1600_xor_bytes(s, m, 0);
    }

    if m.len() == r - 1 {
        p |= 128;
        proof! {
            assert([p]@ =~= seq![p]);
            xor_one_byte(s@, [p]@, m@.len());
        }
        keccakf1600_xor_bytes(s, &[p], m.len());
    } else {
        proof! {
            assert([p]@ =~= seq![p]);
            xor_one_byte(s@, [p]@, m@.len());
        }
        keccakf1600_xor_bytes(s, &[p], m.len());
        p = 128;
        proof! {
            assert([p]@ =~= seq![p]);
            xor_one_byte(s@, [p]@, (r - 1) as nat);
        }
        keccakf1600_xor_bytes(s, &[p], r - 1);
    }
}

/// Block-level Keccak squeeze. The length of `h` must be a multiple of `r`.
#[verus_spec(
    requires
        0 < r <= 200,
        old(h)@.len() % r as nat == 0,
    ensures
        final(s)@ == crate::lemmas::sponge::keccak_permute_blocks(old(s)@, old(h)@.len() / r as nat),
        final(h)@ == crate::lemmas::sponge::keccak_squeeze_blocks(old(s)@, r as nat, old(h)@.len() / r as nat),
)]
fn keccak_squeezeblocks(mut h: &mut [u8], s: &mut [u64; KECCAK_LANES], r: usize) {
    proof_decl! {
        let ghost len = h@.len();
        let ghost final_h = final(h)@;
        let ghost mut blocks = 0nat;
    }
    #[verus_spec(
        invariant
            0 < r <= 200,
            len % r as nat == 0,
            blocks * r + h@.len() == len,
            final_h == crate::lemmas::sponge::keccak_squeeze_blocks(old(s)@, r as nat, blocks) + final(h)@,
            s@ == crate::lemmas::sponge::keccak_permute_blocks(old(s)@, blocks),
        decreases h@.len(),
    )]
    while h.len() >= r {
        let block;
        (block, h) = h.split_at_mut(r);
        proof_decl! {
            let ghost before = block@;
            let ghost final_rest = final(h)@;
        }
        keccakf1600_permute(s);
        keccakf1600_extract_bytes(s, block, 0);
        proof! {
            extract_all(before, s@);
            squeeze_block_step(old(s)@, r as nat, blocks, final_rest);
            blocks = blocks + 1;
        }
    }
    proof! {
        whole_blocks(len, h@.len(), r as nat, blocks);
        assert(final(h)@ =~= Seq::empty());
    }
}

/// Keccak squeeze; can be called on byte-level. Must only be called once.
#[verus_spec(
    requires
        0 < r <= 200,
    ensures
        final(h)@ == kspec::keccak_squeeze_bytes(old(s)@, r as nat, old(h)@.len()),
)]
fn keccak_squeeze_once(mut h: &mut [u8], s: &mut [u64; KECCAK_LANES], r: usize) {
    proof_decl! {
        let ghost want = kspec::keccak_squeeze_bytes(s@, r as nat, h@.len());
        let ghost final_h = final(h)@;
        let ghost mut done = Seq::<u8>::empty();
    }
    #[verus_spec(
        invariant
            0 < r <= 200,
            final_h == done + final(h)@,
            want == done + kspec::keccak_squeeze_bytes(s@, r as nat, h@.len()),
        decreases h@.len(),
    )]
    while !h.is_empty() {
        let block;
        proof! {
        }
        keccakf1600_permute(s);

        let len = if h.len() < r { h.len() } else { r };
        (block, h) = h.split_at_mut(len);
        proof_decl! {
            let ghost before = block@;
        }
        keccakf1600_extract_bytes(s, block, 0);
        proof! {
            extract_all(before, s@);
            done = done + block@;
        }
    }
    proof! {
        assert(final(h)@ =~= Seq::empty());
    }
}

#[verus_verify]
impl Shake128Ctx {
    /// `mlk_shake128_init`
    #[inline(always)]
    #[verus_spec]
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

#[verus_spec(result =>
    ensures
        result is Ok,
        final(state)@ == kspec::keccak_absorb_once(input@, 168, 0x1f),
)]
pub(crate) fn shake128_absorb_once(
    state: &mut Shake128Ctx,
    input: &[u8],
) -> Result<(), Infallible> {
    keccak_absorb_once(&mut state.ctx, SHAKE128_RATE, input, 0x1F);
    Ok(())
}

#[verus_spec(result =>
    requires
        old(output)@.len() % 168 == 0,
    ensures
        result is Ok,
        final(state)@ == crate::lemmas::sponge::keccak_permute_blocks(old(state)@, old(output)@.len() / 168),
        final(output)@ == crate::lemmas::sponge::keccak_squeeze_blocks(old(state)@, 168, old(output)@.len() / 168),
)]
pub(crate) fn shake128_squeezeblocks(
    output: &mut [u8],
    state: &mut Shake128Ctx,
) -> Result<(), Infallible> {
    keccak_squeezeblocks(output, &mut state.ctx, SHAKE128_RATE);
    Ok(())
}

/// SHAKE256 with non-incremental API.
#[verus_spec(result =>
    ensures
        result is Ok,
        final(output)@ == spec::shake256(input@, old(output)@.len()),
)]
pub(crate) fn shake256(output: &mut [u8], input: &[u8]) -> Result<(), Infallible> {
    let mut ctx = Alloc::<[u64; KECCAK_LANES]>::new();
    /* Absorb input */
    keccak_absorb_once(&mut ctx, SHAKE256_RATE, input, 0x1F);
    /* Squeeze output */
    keccak_squeeze_once(output, &mut ctx, SHAKE256_RATE);
    Ok(())
}

/// SHA3-256 with non-incremental API.
#[verus_spec(result =>
    ensures
        result is Ok,
        final(output)@ == spec::sha3_256(input@),
)]
pub(crate) fn sha3_256(output: &mut [u8; 32], input: &[u8]) -> Result<(), Infallible> {
    let mut ctx = Alloc::<[u64; KECCAK_LANES]>::new();
    /* Absorb input */
    keccak_absorb_once(&mut ctx, SHA3_256_RATE, input, 0x06);
    /* Squeeze output */
    keccak_squeeze_once(output, &mut ctx, SHA3_256_RATE);
    Ok(())
}

/// SHA3-512 with non-incremental API.
#[verus_spec(result =>
    ensures
        result is Ok,
        final(output)@ == spec::sha3_512(input@),
)]
pub(crate) fn sha3_512(output: &mut [u8; 64], input: &[u8]) -> Result<(), Infallible> {
    let mut ctx = Alloc::<[u64; KECCAK_LANES]>::new();
    /* Absorb input */
    keccak_absorb_once(&mut ctx, SHA3_512_RATE, input, 0x06);
    /* Squeeze output */
    keccak_squeeze_once(output, &mut ctx, SHA3_512_RATE);
    Ok(())
}
