// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Access to the bytes of the Keccak state. The specification handles one byte at
// a time; the code handles whole lanes where it can.

use crate::lemmas::sponge::*;
use crate::specs::fips202::*;
use crate::specs::fips202::keccak::*;
use vstd::bytes::*;
use vstd::prelude::*;

verus! {

/// The specification has the positions of bytes in u32, the code in usize.
pub(crate) proof fn byte_position(p: usize)
    requires
        p < 200,
    ensures
        p >> 3 == p / 8,
        (p & 0x07) == p % 8,
        (p as u32) >> 3 == p / 8,
        8u32.wrapping_mul((p as u32) & 0x07) == 8 * (p % 8),
{
    let q = p as u32;
    assert(p >> 3 == p / 8 && (p & 0x07) == p % 8) by (bit_vector)
        requires
            p < 200,
    ;
    assert(q >> 3 == q / 8 && (q & 0x07) == q % 8) by (bit_vector);
}

pub(crate) proof fn state_byte_eq(state: Seq<u64>, p: usize)
    requires
        p < 200,
    ensures
        keccak_state_byte(state, p as u32)
            == ((state[(p >> 3) as int] >> (8 * (p & 0x07)) as usize) & 0xff) as u8,
{
    byte_position(p);
}

pub(crate) proof fn xor_byte_eq(state: Seq<u64>, p: usize, value: u8)
    requires
        p < 200,
    ensures
        keccak_xor_byte(state, p as u32, value) == state.update(
            (p >> 3) as int,
            state[(p >> 3) as int] ^ ((value as u64) << (8 * (p & 0x07)) as usize),
        ),
{
    byte_position(p);
}

/// The bytes of lane `i`
pub(crate) proof fn state_lane_bytes(state: Seq<u64>, i: int)
    requires
        0 <= i < 25,
    ensures
        forall|j: int| 0 <= j < 8 ==> #[trigger] spec_u64_to_le_bytes(state[i])[j]
            == keccak_state_byte(state, (8 * i + j) as u32),
{
    let x = state[i];
    spec_u64_to_le_bytes_to_open(x);
    assert(x >> 0 == x) by (bit_vector);
    assert forall|j: int| 0 <= j < 8 implies #[trigger] spec_u64_to_le_bytes(x)[j]
        == keccak_state_byte(state, (8 * i + j) as u32) by {
        byte_position((8 * i + j) as usize);
    }
}

/// Copying whole lanes copies their bytes.
pub(crate) proof fn extract_lane_step(
    before: Seq<u8>,
    after: Seq<u8>,
    initial: Seq<u8>,
    state: Seq<u64>,
    i: nat,
)
    requires
        i < 25,
        8 * i + 8 <= initial.len(),
        before == keccak_extract_bytes(initial, state, 0, 8 * i),
        after == before.subrange(0, 8 * i as int) + spec_u64_to_le_bytes(state[i as int])
            + before.subrange(8 * i as int + 8, before.len() as int),
    ensures
        after == keccak_extract_bytes(initial, state, 0, 8 * (i + 1)),
{
    lemma_auto_spec_u64_to_from_le_bytes();
    state_lane_bytes(state, i as int);
    let want = keccak_extract_bytes(initial, state, 0, 8 * (i + 1));
    assert forall|k: int| 0 <= k < after.len() implies after[k] == want[k] by {
        if 8 * i <= k < 8 * i + 8 {
            let j = k - 8 * i;
            assert(after[k] == spec_u64_to_le_bytes(state[i as int])[j]);
        }
    }
    assert(after =~= want);
}

proof fn le_bytes_xor(s: u64, b: Seq<u8>)
    requires
        b.len() == 8,
    ensures
        s ^ spec_u64_from_le_bytes(b)
            == s ^ ((b[0] as u64) << 0) ^ ((b[1] as u64) << 8) ^ ((b[2] as u64) << 16)
                ^ ((b[3] as u64) << 24) ^ ((b[4] as u64) << 32) ^ ((b[5] as u64) << 40)
                ^ ((b[6] as u64) << 48) ^ ((b[7] as u64) << 56),
{
    lemma_auto_spec_u64_to_from_le_bytes();
    let x = spec_u64_from_le_bytes(b);
    spec_u64_to_le_bytes_to_open(x);
    assert(spec_u64_to_le_bytes(x) == b);
    assert(s ^ x == s ^ ((((x >> 0) & 0xff) as u8 as u64) << 0)
        ^ ((((x >> 8) & 0xff) as u8 as u64) << 8)
        ^ ((((x >> 16) & 0xff) as u8 as u64) << 16)
        ^ ((((x >> 24) & 0xff) as u8 as u64) << 24)
        ^ ((((x >> 32) & 0xff) as u8 as u64) << 32)
        ^ ((((x >> 40) & 0xff) as u8 as u64) << 40)
        ^ ((((x >> 48) & 0xff) as u8 as u64) << 48)
        ^ ((((x >> 56) & 0xff) as u8 as u64) << 56)) by (bit_vector);
    assert(x >> 0 == x) by (bit_vector);
}

/// XORing a whole lane XORs its bytes.
pub(crate) proof fn xor_lane_step(state: Seq<u64>, input: Seq<u8>, i: nat)
    requires
        state.len() == 25,
        i < 25,
        8 * i + 8 <= input.len(),
    ensures
        ({
            let before = keccak_xor_bytes(state, input, 0, 8 * i);
            keccak_xor_bytes(state, input, 0, 8 * (i + 1)) == before.update(
                i as int,
                before[i as int] ^ spec_u64_from_le_bytes(
                    input.subrange(8 * i as int, 8 * i as int + 8),
                ),
            )
        }),
{
    let before = keccak_xor_bytes(state, input, 0, 8 * i);
    let b = input.subrange(8 * i as int, 8 * i as int + 8);
    keccak_xor_bytes_len(state, input, 0, 8 * i);
    le_bytes_xor(before[i as int], b);
    let s1 = xor_step(state, input, before, i, 0, b);
    let s2 = xor_step(state, input, s1, i, 1, b);
    let s3 = xor_step(state, input, s2, i, 2, b);
    let s4 = xor_step(state, input, s3, i, 3, b);
    let s5 = xor_step(state, input, s4, i, 4, b);
    let s6 = xor_step(state, input, s5, i, 5, b);
    let s7 = xor_step(state, input, s6, i, 6, b);
    let s8 = xor_step(state, input, s7, i, 7, b);
    assert(s8 =~= before.update(i as int, before[i as int] ^ spec_u64_from_le_bytes(b)));
}

/// Byte `j` of lane `i`
proof fn xor_step(
    state: Seq<u64>,
    input: Seq<u8>,
    s: Seq<u64>,
    i: nat,
    j: nat,
    b: Seq<u8>,
) -> (r: Seq<u64>)
    requires
        state.len() == 25,
        s.len() == 25,
        i < 25,
        j < 8,
        8 * i + 8 <= input.len(),
        b == input.subrange(8 * i as int, 8 * i as int + 8),
        s == keccak_xor_bytes(state, input, 0, 8 * i + j),
    ensures
        r == keccak_xor_bytes(state, input, 0, 8 * i + j + 1),
        r == s.update(i as int, s[i as int] ^ ((b[j as int] as u64) << (8 * j) as usize)),
{
    let p = (8 * i + j) as usize;
    byte_position(p);
    keccak_xor_bytes(state, input, 0, 8 * i + j + 1)
}

/// XORing one byte
pub(crate) proof fn xor_one_byte(state: Seq<u64>, input: Seq<u8>, offset: nat)
    requires
        input.len() == 1,
    ensures
        keccak_xor_bytes(state, input, offset, 1)
            == keccak_xor_byte(state, offset as u32, input[0]),
{
    reveal_with_fuel(keccak_xor_bytes, 2);
}

/// Extracting as many bytes as fit
pub(crate) proof fn extract_all(initial: Seq<u8>, state: Seq<u64>)
    requires
        state.len() == 25,
        initial.len() <= 200,
    ensures
        keccak_extract_bytes(initial, state, 0, initial.len())
            == keccak_state_prefix(state, initial.len()),
{
    assert(keccak_extract_bytes(initial, state, 0, initial.len())
        =~= keccak_state_prefix(state, initial.len()));
}

/// `state` is the state after absorbing the first `blocks` blocks of `input`,
/// and `rest` is what is left of it. Opaque, as the code absorbs four inputs at
/// once.
#[verifier::opaque]
pub(crate) open spec fn absorb_progress(
    input: Seq<u8>,
    rest: Seq<u8>,
    state: Seq<u64>,
    rate: nat,
    blocks: nat,
) -> bool {
    &&& blocks * rate + rest.len() == input.len()
    &&& rest == input.subrange((blocks * rate) as int, input.len() as int)
    &&& state == keccak_absorb_blocks(input, rate, blocks)
}

pub(crate) proof fn absorb_progress_init(input: Seq<u8>, state: Seq<u64>, rate: nat)
    requires
        state =~= keccak_zero_state(),
    ensures
        absorb_progress(input, input, state, rate, 0),
{
    reveal(absorb_progress);
    assert(input.subrange(0, input.len() as int) =~= input);
}

pub(crate) proof fn absorb_progress_step(
    input: Seq<u8>,
    rest: Seq<u8>,
    state: Seq<u64>,
    rate: nat,
    blocks: nat,
)
    requires
        0 < rate <= 200,
        rate <= rest.len(),
        absorb_progress(input, rest, state, rate, blocks),
    ensures
        absorb_progress(
            input,
            rest.subrange(rate as int, rest.len() as int),
            keccak_f1600(keccak_xor_bytes(state, rest.subrange(0, rate as int), 0, rate)),
            rate,
            blocks + 1,
        ),
{
    reveal(absorb_progress);
    assert((blocks + 1) * rate == blocks * rate + rate) by (nonlinear_arith);
    assert(rest.subrange(0, rate as int)
        =~= input.subrange((blocks * rate) as int, ((blocks + 1) * rate) as int));
    assert(rest.subrange(rate as int, rest.len() as int)
        =~= input.subrange(((blocks + 1) * rate) as int, input.len() as int));
}

/// Only the last, partial block and the padding are left.
pub(crate) proof fn absorb_progress_done(
    input: Seq<u8>,
    rest: Seq<u8>,
    state: Seq<u64>,
    rate: nat,
    suffix: u8,
    blocks: nat,
)
    requires
        rest.len() < rate <= 200,
        absorb_progress(input, rest, state, rate, blocks),
    ensures
        state.len() == 25,
        keccak_absorb_once(input, rate, suffix)
            == keccak_absorb_padding(state, rest, rate, suffix),
{
    reveal(absorb_progress);
    whole_blocks(input.len(), rest.len(), rate, blocks);
    keccak_absorb_blocks_len(input, rate, blocks);
}

/// `blocks` is the number of whole blocks in `len` bytes, if fewer than `rate`
/// are left.
pub(crate) proof fn whole_blocks(len: nat, rest: nat, rate: nat, blocks: nat)
    requires
        rest < rate,
        blocks * rate + rest == len,
    ensures
        blocks == len / rate,
        rest == len % rate,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        len as int,
        rate as int,
        blocks as int,
        rest as int,
    );
}

/// Squeezes one block; `rest` is the output after it.
pub(crate) proof fn squeeze_block_step(state: Seq<u64>, rate: nat, blocks: nat, rest: Seq<u8>)
    requires
        state.len() == 25,
        0 < rate <= 200,
    ensures
        keccak_f1600(keccak_permute_blocks(state, blocks))
            == keccak_permute_blocks(state, blocks + 1),
        (blocks + 1) * rate == blocks * rate + rate,
        keccak_squeeze_blocks(state, rate, blocks + 1) + rest
            == keccak_squeeze_blocks(state, rate, blocks)
                + (keccak_state_prefix(keccak_permute_blocks(state, blocks + 1), rate) + rest),
{
    assert((blocks + 1) * rate == blocks * rate + rate) by (nonlinear_arith);
    assert(keccak_squeeze_blocks(state, rate, blocks + 1) + rest
        =~= keccak_squeeze_blocks(state, rate, blocks)
            + (keccak_state_prefix(keccak_permute_blocks(state, blocks + 1), rate) + rest));
}

/// The first `blocks` blocks of `out` are squeezed from `initial`, and `state` is
/// the state after that. Opaque, as the code squeezes four outputs at once.
#[verifier::opaque]
pub(crate) open spec fn squeeze_progress(
    initial: Seq<u64>,
    state: Seq<u64>,
    out: Seq<u8>,
    rate: nat,
    blocks: nat,
) -> bool {
    &&& blocks * rate <= out.len()
    &&& out.subrange(0, (blocks * rate) as int) == keccak_squeeze_blocks(initial, rate, blocks)
    &&& state == keccak_permute_blocks(initial, blocks)
}

pub(crate) proof fn squeeze_progress_init(out: Seq<u8>, state: Seq<u64>, rate: nat)
    ensures
        squeeze_progress(state, state, out, rate, 0),
{
    reveal(squeeze_progress);
    assert(out.subrange(0, 0) =~= Seq::empty());
}

pub(crate) proof fn squeeze_progress_step(
    initial: Seq<u64>,
    state: Seq<u64>,
    before: Seq<u8>,
    after: Seq<u8>,
    rate: nat,
    blocks: nat,
    offset: int,
)
    requires
        initial.len() == 25,
        0 < rate <= 200,
        squeeze_progress(initial, state, before, rate, blocks),
        offset == blocks * rate,
        offset + rate <= before.len(),
        after == before.subrange(0, offset) + keccak_extract_bytes(
            before.subrange(offset, offset + rate),
            keccak_f1600(state),
            0,
            rate,
        ) + before.subrange(offset + rate, before.len() as int),
    ensures
        squeeze_progress(initial, keccak_f1600(state), after, rate, blocks + 1),
{
    reveal(squeeze_progress);
    let next = keccak_f1600(state);
    keccak_permute_blocks_len(initial, blocks + 1);
    extract_all(before.subrange(offset, offset + rate), next);
    assert((blocks + 1) * rate == offset + rate) by (nonlinear_arith)
        requires
            offset == blocks * rate,
    ;
    assert(after.subrange(0, offset + rate)
        =~= before.subrange(0, offset) + keccak_state_prefix(next, rate));
}

pub(crate) proof fn squeeze_progress_done(
    initial: Seq<u64>,
    state: Seq<u64>,
    out: Seq<u8>,
    rate: nat,
    blocks: nat,
)
    requires
        squeeze_progress(initial, state, out, rate, blocks),
        out.len() == blocks * rate,
    ensures
        out == keccak_squeeze_blocks(initial, rate, blocks),
        state == keccak_permute_blocks(initial, blocks),
{
    reveal(squeeze_progress);
    assert(out.subrange(0, out.len() as int) =~= out);
}

proof fn keccak_permute_blocks_len(state: Seq<u64>, blocks: nat)
    requires
        state.len() == 25,
    ensures
        keccak_permute_blocks(state, blocks).len() == 25,
    decreases blocks,
{
    if blocks > 0 {
        keccak_permute_blocks_len(state, (blocks - 1) as nat);
        keccak_f1600_len(keccak_permute_blocks(state, (blocks - 1) as nat));
    }
}

/// The output of SHAKE256 if its length is a multiple of the rate
pub(crate) proof fn shake256_whole_blocks(input: Seq<u8>, len: nat, blocks: nat, rest: nat)
    requires
        rest < 136,
        blocks * 136 + rest == len,
    ensures
        rest == 0 ==> shake256(input, len)
            == keccak_squeeze_blocks(keccak_absorb_once(input, 136, 0x1f), 136, blocks),
{
    if rest == 0 {
        let state = keccak_absorb_once(input, 136, 0x1f);
        keccak_absorb_once_len(input, 136, 0x1f);
        keccak_squeeze_bytes_blocks(state, 136, blocks, 0);
        assert(shake256(input, len) =~= keccak_squeeze_blocks(state, 136, blocks));
    }
}

/// The output of SHAKE256 if only a part of the last block, `last`, is needed
pub(crate) proof fn shake256_last_block(
    input: Seq<u8>,
    len: nat,
    blocks: nat,
    rest: nat,
    last: Seq<u8>,
)
    requires
        0 < rest < 136,
        blocks * 136 + rest == len,
        last == keccak_squeeze_blocks(
            keccak_permute_blocks(keccak_absorb_once(input, 136, 0x1f), blocks),
            136,
            1,
        ),
    ensures
        shake256(input, len)
            == keccak_squeeze_blocks(keccak_absorb_once(input, 136, 0x1f), 136, blocks)
                + last.subrange(0, rest as int),
{
    let state = keccak_absorb_once(input, 136, 0x1f);
    keccak_absorb_once_len(input, 136, 0x1f);
    keccak_squeeze_bytes_blocks(state, 136, blocks, rest);
    reveal_with_fuel(keccak_squeeze_blocks, 2);
    reveal_with_fuel(keccak_permute_blocks, 2);
    assert(last.subrange(0, rest as int)
        =~= keccak_state_prefix(keccak_permute_blocks(state, blocks + 1), rest));
}

} // verus!
