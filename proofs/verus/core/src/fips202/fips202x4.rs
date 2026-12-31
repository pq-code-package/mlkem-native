// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Four-fold batched SHAKE; mirrors `mlkem/src/fips202/fips202x4.c`.

use super::fips202::{SHAKE128_RATE, SHAKE256_RATE};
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

/// Context for the non-incremental four-fold batched SHAKE API. Zeroized when
/// dropped, which replaces `mlk_shake128x4_release`.
#[verus_verify]
#[repr(C, align(32))]
pub(crate) struct Shake128x4Ctx {
    ctx: [[u64; KECCAK_LANES]; KECCAK_WAY],
}

#[cfg(verus_only)]
verus! {

impl View for Shake128x4Ctx {
    type V = Seq<Seq<u64>>;

    closed spec fn view(&self) -> Seq<Seq<u64>> {
        Seq::new(4, |i: int| self.ctx@[i]@)
    }
}

} // verus!

type Shake256x4Ctx = Shake128x4Ctx;

/// The inputs must have the same length.
#[allow(clippy::too_many_arguments)]
#[verus_spec(
    requires
        0 < r <= 200,
        in0@.len() == in1@.len() == in2@.len() == in3@.len(),
        old(s)@[0]@ == kspec::keccak_zero_state(),
        old(s)@[1]@ == kspec::keccak_zero_state(),
        old(s)@[2]@ == kspec::keccak_zero_state(),
        old(s)@[3]@ == kspec::keccak_zero_state(),
    ensures
        final(s)@[0]@ == kspec::keccak_absorb_once(in0@, r as nat, p),
        final(s)@[1]@ == kspec::keccak_absorb_once(in1@, r as nat, p),
        final(s)@[2]@ == kspec::keccak_absorb_once(in2@, r as nat, p),
        final(s)@[3]@ == kspec::keccak_absorb_once(in3@, r as nat, p),
)]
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
    proof_decl! {
        let ghost (input0, input1, input2, input3) = (in0@, in1@, in2@, in3@);
        let ghost suffix = p;
        let ghost mut blocks = 0nat;
    }
    proof! {
        absorb_progress_init(in0@, s@[0]@, r as nat);
        absorb_progress_init(in1@, s@[1]@, r as nat);
        absorb_progress_init(in2@, s@[2]@, r as nat);
        absorb_progress_init(in3@, s@[3]@, r as nat);
    }

    #[verus_spec(
        invariant
            0 < r <= 200,
            inlen == in0@.len(),
            in0@.len() == in1@.len() == in2@.len() == in3@.len(),
            absorb_progress(input0, in0@, s@[0]@, r as nat, blocks),
            absorb_progress(input1, in1@, s@[1]@, r as nat, blocks),
            absorb_progress(input2, in2@, s@[2]@, r as nat, blocks),
            absorb_progress(input3, in3@, s@[3]@, r as nat, blocks),
        decreases inlen,
    )]
    while inlen >= r {
        proof! {
            absorb_progress_step(input0, in0@, s@[0]@, r as nat, blocks);
            absorb_progress_step(input1, in1@, s@[1]@, r as nat, blocks);
            absorb_progress_step(input2, in2@, s@[2]@, r as nat, blocks);
            absorb_progress_step(input3, in3@, s@[3]@, r as nat, blocks);
        }
        keccakf1600x4_xor_bytes(s, &in0[..r], &in1[..r], &in2[..r], &in3[..r], 0);
        keccakf1600x4_permute(s);

        in0 = &in0[r..];
        in1 = &in1[r..];
        in2 = &in2[r..];
        in3 = &in3[r..];
        inlen -= r;
        proof! {
            blocks = blocks + 1;
        }
    }
    proof! {
        absorb_progress_done(input0, in0@, s@[0]@, r as nat, suffix, blocks);
        absorb_progress_done(input1, in1@, s@[1]@, r as nat, suffix, blocks);
        absorb_progress_done(input2, in2@, s@[2]@, r as nat, suffix, blocks);
        absorb_progress_done(input3, in3@, s@[3]@, r as nat, suffix, blocks);
    }

    if inlen > 0 {
        keccakf1600x4_xor_bytes(s, in0, in1, in2, in3, 0);
    }

    if inlen == r - 1 {
        p |= 128;
        proof! {
            assert([p]@ =~= seq![p]);
            xor_one_byte(s@[0]@, [p]@, inlen as nat);
            xor_one_byte(s@[1]@, [p]@, inlen as nat);
            xor_one_byte(s@[2]@, [p]@, inlen as nat);
            xor_one_byte(s@[3]@, [p]@, inlen as nat);
        }
        keccakf1600x4_xor_bytes(s, &[p], &[p], &[p], &[p], inlen);
    } else {
        proof! {
            assert([p]@ =~= seq![p]);
            xor_one_byte(s@[0]@, [p]@, inlen as nat);
            xor_one_byte(s@[1]@, [p]@, inlen as nat);
            xor_one_byte(s@[2]@, [p]@, inlen as nat);
            xor_one_byte(s@[3]@, [p]@, inlen as nat);
        }
        keccakf1600x4_xor_bytes(s, &[p], &[p], &[p], &[p], inlen);
        p = 128;
        proof! {
            assert([p]@ =~= seq![p]);
            xor_one_byte(s@[0]@, [p]@, (r - 1) as nat);
            xor_one_byte(s@[1]@, [p]@, (r - 1) as nat);
            xor_one_byte(s@[2]@, [p]@, (r - 1) as nat);
            xor_one_byte(s@[3]@, [p]@, (r - 1) as nat);
        }
        keccakf1600x4_xor_bytes(s, &[p], &[p], &[p], &[p], r - 1);
    }
}

/// The outputs must have the same length, a multiple of `r`.
#[verus_spec(
    requires
        0 < r <= 200,
        old(out0)@.len() % r as nat == 0,
        old(out0)@.len() == old(out1)@.len() == old(out2)@.len() == old(out3)@.len(),
    ensures
        final(s)@[0]@
            == crate::lemmas::sponge::keccak_permute_blocks(old(s)@[0]@, old(out0)@.len() / r as nat),
        final(s)@[1]@
            == crate::lemmas::sponge::keccak_permute_blocks(old(s)@[1]@, old(out0)@.len() / r as nat),
        final(s)@[2]@
            == crate::lemmas::sponge::keccak_permute_blocks(old(s)@[2]@, old(out0)@.len() / r as nat),
        final(s)@[3]@
            == crate::lemmas::sponge::keccak_permute_blocks(old(s)@[3]@, old(out0)@.len() / r as nat),
        final(out0)@
            == crate::lemmas::sponge::keccak_squeeze_blocks(old(s)@[0]@, r as nat, old(out0)@.len() / r as nat),
        final(out1)@
            == crate::lemmas::sponge::keccak_squeeze_blocks(old(s)@[1]@, r as nat, old(out0)@.len() / r as nat),
        final(out2)@
            == crate::lemmas::sponge::keccak_squeeze_blocks(old(s)@[2]@, r as nat, old(out0)@.len() / r as nat),
        final(out3)@
            == crate::lemmas::sponge::keccak_squeeze_blocks(old(s)@[3]@, r as nat, old(out0)@.len() / r as nat),
)]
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
    proof_decl! {
        let ghost total = nblocks as nat;
        let ghost mut blocks = 0nat;
    }
    proof! {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(out0@.len() as int, r as int);
        assert(total * r == r * total) by (nonlinear_arith);
        squeeze_progress_init(out0@, s@[0]@, r as nat);
        squeeze_progress_init(out1@, s@[1]@, r as nat);
        squeeze_progress_init(out2@, s@[2]@, r as nat);
        squeeze_progress_init(out3@, s@[3]@, r as nat);
    }
    #[verus_spec(
        invariant
            0 < r <= 200,
            blocks + nblocks == total,
            current_offset == blocks * r,
            total * r == old(out0)@.len(),
            total * r <= usize::MAX,
            old(out0)@.len() == out0@.len() == out1@.len() == out2@.len() == out3@.len(),
            squeeze_progress(old(s)@[0]@, s@[0]@, out0@, r as nat, blocks),
            squeeze_progress(old(s)@[1]@, s@[1]@, out1@, r as nat, blocks),
            squeeze_progress(old(s)@[2]@, s@[2]@, out2@, r as nat, blocks),
            squeeze_progress(old(s)@[3]@, s@[3]@, out3@, r as nat, blocks),
        decreases nblocks,
    )]
    while nblocks > 0 {
        proof! {
            assert(blocks * r + r <= total * r) by (nonlinear_arith)
                requires
                    blocks + 1 <= total,
            ;
        }
        proof_decl! {
            let ghost (before, before0, before1, before2, before3) = (s@, out0@, out1@, out2@, out3@);
        }
        keccakf1600x4_permute(s);
        keccakf1600x4_extract_bytes(
            s,
            &mut out0[current_offset..current_offset + r],
            &mut out1[current_offset..current_offset + r],
            &mut out2[current_offset..current_offset + r],
            &mut out3[current_offset..current_offset + r],
            0,
        );
        proof! {
            assert((blocks + 1) * r == blocks * r + r) by (nonlinear_arith);
            squeeze_progress_step(
                old(s)@[0]@, before[0]@, before0, out0@, r as nat, blocks,
                current_offset as int,
            );
            squeeze_progress_step(
                old(s)@[1]@, before[1]@, before1, out1@, r as nat, blocks,
                current_offset as int,
            );
            squeeze_progress_step(
                old(s)@[2]@, before[2]@, before2, out2@, r as nat, blocks,
                current_offset as int,
            );
            squeeze_progress_step(
                old(s)@[3]@, before[3]@, before3, out3@, r as nat, blocks,
                current_offset as int,
            );
            blocks = blocks + 1;
        }
        current_offset += r;
        nblocks -= 1;
    }
    proof! {
        squeeze_progress_done(old(s)@[0]@, s@[0]@, out0@, r as nat, blocks);
        squeeze_progress_done(old(s)@[1]@, s@[1]@, out1@, r as nat, blocks);
        squeeze_progress_done(old(s)@[2]@, s@[2]@, out2@, r as nat, blocks);
        squeeze_progress_done(old(s)@[3]@, s@[3]@, out3@, r as nat, blocks);
    }
}

#[verus_verify]
impl Shake128x4Ctx {
    /// `mlk_shake128x4_init`
    #[inline(always)]
    #[verus_spec]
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

#[verus_spec(result =>
    requires
        in0@.len() == in1@.len() == in2@.len() == in3@.len(),
    ensures
        result is Ok,
        final(state)@[0] == kspec::keccak_absorb_once(in0@, 168, 0x1f),
        final(state)@[1] == kspec::keccak_absorb_once(in1@, 168, 0x1f),
        final(state)@[2] == kspec::keccak_absorb_once(in2@, 168, 0x1f),
        final(state)@[3] == kspec::keccak_absorb_once(in3@, 168, 0x1f),
)]
pub(crate) fn shake128x4_absorb_once(
    state: &mut Shake128x4Ctx,
    in0: &[u8],
    in1: &[u8],
    in2: &[u8],
    in3: &[u8],
) -> Result<(), Infallible> {
    state.ctx = [[0; KECCAK_LANES]; KECCAK_WAY];
    proof! {
        assert(state.ctx@[0]@ =~= kspec::keccak_zero_state());
        assert(state.ctx@[1]@ =~= kspec::keccak_zero_state());
        assert(state.ctx@[2]@ =~= kspec::keccak_zero_state());
        assert(state.ctx@[3]@ =~= kspec::keccak_zero_state());
    }
    keccak_absorb_once_x4(&mut state.ctx, SHAKE128_RATE, in0, in1, in2, in3, 0x1F);
    Ok(())
}

#[verus_spec(result =>
    requires
        old(out0)@.len() % 168 == 0,
        old(out0)@.len() == old(out1)@.len() == old(out2)@.len() == old(out3)@.len(),
    ensures
        result is Ok,
        final(state)@[0] == crate::lemmas::sponge::keccak_permute_blocks(old(state)@[0], old(out0)@.len() / 168),
        final(state)@[1] == crate::lemmas::sponge::keccak_permute_blocks(old(state)@[1], old(out0)@.len() / 168),
        final(state)@[2] == crate::lemmas::sponge::keccak_permute_blocks(old(state)@[2], old(out0)@.len() / 168),
        final(state)@[3] == crate::lemmas::sponge::keccak_permute_blocks(old(state)@[3], old(out0)@.len() / 168),
        final(out0)@ == crate::lemmas::sponge::keccak_squeeze_blocks(old(state)@[0], 168, old(out0)@.len() / 168),
        final(out1)@ == crate::lemmas::sponge::keccak_squeeze_blocks(old(state)@[1], 168, old(out0)@.len() / 168),
        final(out2)@ == crate::lemmas::sponge::keccak_squeeze_blocks(old(state)@[2], 168, old(out0)@.len() / 168),
        final(out3)@ == crate::lemmas::sponge::keccak_squeeze_blocks(old(state)@[3], 168, old(out0)@.len() / 168),
)]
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

#[verus_spec(
    requires
        in0@.len() == in1@.len() == in2@.len() == in3@.len(),
    ensures
        final(state)@[0] == kspec::keccak_absorb_once(in0@, 136, 0x1f),
        final(state)@[1] == kspec::keccak_absorb_once(in1@, 136, 0x1f),
        final(state)@[2] == kspec::keccak_absorb_once(in2@, 136, 0x1f),
        final(state)@[3] == kspec::keccak_absorb_once(in3@, 136, 0x1f),
)]
fn shake256x4_absorb_once(
    state: &mut Shake256x4Ctx,
    in0: &[u8],
    in1: &[u8],
    in2: &[u8],
    in3: &[u8],
) {
    state.ctx = [[0; KECCAK_LANES]; KECCAK_WAY];
    proof! {
        assert(state.ctx@[0]@ =~= kspec::keccak_zero_state());
        assert(state.ctx@[1]@ =~= kspec::keccak_zero_state());
        assert(state.ctx@[2]@ =~= kspec::keccak_zero_state());
        assert(state.ctx@[3]@ =~= kspec::keccak_zero_state());
    }
    keccak_absorb_once_x4(&mut state.ctx, SHAKE256_RATE, in0, in1, in2, in3, 0x1F);
}

#[verus_spec(
    requires
        old(out0)@.len() % 136 == 0,
        old(out0)@.len() == old(out1)@.len() == old(out2)@.len() == old(out3)@.len(),
    ensures
        final(state)@[0]
            == crate::lemmas::sponge::keccak_permute_blocks(old(state)@[0], old(out0)@.len() / 136),
        final(state)@[1]
            == crate::lemmas::sponge::keccak_permute_blocks(old(state)@[1], old(out0)@.len() / 136),
        final(state)@[2]
            == crate::lemmas::sponge::keccak_permute_blocks(old(state)@[2], old(out0)@.len() / 136),
        final(state)@[3]
            == crate::lemmas::sponge::keccak_permute_blocks(old(state)@[3], old(out0)@.len() / 136),
        final(out0)@
            == crate::lemmas::sponge::keccak_squeeze_blocks(old(state)@[0], 136, old(out0)@.len() / 136),
        final(out1)@
            == crate::lemmas::sponge::keccak_squeeze_blocks(old(state)@[1], 136, old(out0)@.len() / 136),
        final(out2)@
            == crate::lemmas::sponge::keccak_squeeze_blocks(old(state)@[2], 136, old(out0)@.len() / 136),
        final(out3)@
            == crate::lemmas::sponge::keccak_squeeze_blocks(old(state)@[3], 136, old(out0)@.len() / 136),
)]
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
#[verus_spec(result =>
    requires
        in0@.len() == in1@.len() == in2@.len() == in3@.len(),
        old(out0)@.len() == old(out1)@.len() == old(out2)@.len() == old(out3)@.len(),
    ensures
        result is Ok,
        final(out0)@ == spec::shake256(in0@, old(out0)@.len()),
        final(out1)@ == spec::shake256(in1@, old(out1)@.len()),
        final(out2)@ == spec::shake256(in2@, old(out2)@.len()),
        final(out3)@ == spec::shake256(in3@, old(out3)@.len()),
)]
#[verifier::rlimit(20)]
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
    proof_decl! {
        let ghost len = out0@.len();
    }
    let mut tmp = Alloc::<[[u8; SHAKE256_RATE]; KECCAK_WAY]>::new();

    shake256x4_absorb_once(&mut statex, in0, in1, in2, in3);
    let (out0, last0) = out0.split_at_mut(nblocks * SHAKE256_RATE);
    let (out1, last1) = out1.split_at_mut(nblocks * SHAKE256_RATE);
    let (out2, last2) = out2.split_at_mut(nblocks * SHAKE256_RATE);
    let (out3, last3) = out3.split_at_mut(nblocks * SHAKE256_RATE);
    proof_decl! {
        let ghost absorbed = statex@;
    }
    shake256x4_squeezeblocks(out0, out1, out2, out3, &mut statex);

    let outlen = last0.len();
    proof! {
        shake256_whole_blocks(in0@, len, nblocks as nat, outlen as nat);
        shake256_whole_blocks(in1@, len, nblocks as nat, outlen as nat);
        shake256_whole_blocks(in2@, len, nblocks as nat, outlen as nat);
        shake256_whole_blocks(in3@, len, nblocks as nat, outlen as nat);
    }
    if outlen != 0 {
        let [tmp0, tmp1, tmp2, tmp3] = &mut *tmp;
        shake256x4_squeezeblocks(tmp0, tmp1, tmp2, tmp3, &mut statex);
        proof! {
            shake256_last_block(in0@, len, nblocks as nat, outlen as nat, tmp0@);
            shake256_last_block(in1@, len, nblocks as nat, outlen as nat, tmp1@);
            shake256_last_block(in2@, len, nblocks as nat, outlen as nat, tmp2@);
            shake256_last_block(in3@, len, nblocks as nat, outlen as nat, tmp3@);
        }
        last0.copy_from_slice(&tmp0[..outlen]);
        last1.copy_from_slice(&tmp1[..outlen]);
        last2.copy_from_slice(&tmp2[..outlen]);
        last3.copy_from_slice(&tmp3[..outlen]);
    }
    Ok(())
}
