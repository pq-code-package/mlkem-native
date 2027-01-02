// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// FIPS 202: the permutation Keccak-f[1600], and the sponge construction for
// messages and outputs that consist of whole bytes.

use vstd::prelude::*;

verus! {

/// Byte `position` of the state, where each lane is little-endian
pub open spec fn keccak_state_byte(state: Seq<u64>, position: u32) -> u8
    recommends
        state.len() == 25,
        position < 200,
{
    ((state[(position >> 3) as int] >> 8u32.wrapping_mul(position & 0x07)) & 0xff) as u8
}

/// XOR of `value` into byte `position` of the state
pub open spec fn keccak_xor_byte(state: Seq<u64>, position: u32, value: u8) -> Seq<u64>
    recommends
        state.len() == 25,
        position < 200,
{
    let lane = position >> 3;
    let shift = 8u32.wrapping_mul(position & 0x07);
    state.update(lane as int, state[lane as int] ^ ((value as u64) << shift))
}

/// XOR of the first `count` bytes of `input` into the state, from byte `offset`
pub open spec fn keccak_xor_bytes(
    state: Seq<u64>,
    input: Seq<u8>,
    offset: nat,
    count: nat,
) -> Seq<u64>
    recommends
        state.len() == 25,
        count <= input.len(),
        offset + count <= 200,
    decreases count,
{
    if count == 0 {
        state
    } else {
        keccak_xor_byte(
            keccak_xor_bytes(state, input, offset, (count - 1) as nat),
            (offset + count - 1) as u32,
            input[(count - 1) as int],
        )
    }
}

/// FIPS 202 Keccak-f[1600] rotation.
pub open spec fn keccak_rotate_left(value: u64, offset: i32) -> u64
    recommends
        0 < offset < 64,
{
    (value << offset) ^ (value >> (64i32 - offset))
}

/// The theta step, with lanes in FIPS 202's `x + 5y` order.
pub open spec fn keccak_theta(state: Seq<u64>) -> Seq<u64>
    recommends
        state.len() == 25,
{
    let c0 = state[0] ^ state[5] ^ state[10] ^ state[15] ^ state[20];
    let c1 = state[1] ^ state[6] ^ state[11] ^ state[16] ^ state[21];
    let c2 = state[2] ^ state[7] ^ state[12] ^ state[17] ^ state[22];
    let c3 = state[3] ^ state[8] ^ state[13] ^ state[18] ^ state[23];
    let c4 = state[4] ^ state[9] ^ state[14] ^ state[19] ^ state[24];
    let d0 = c4 ^ keccak_rotate_left(c1, 1);
    let d1 = c0 ^ keccak_rotate_left(c2, 1);
    let d2 = c1 ^ keccak_rotate_left(c3, 1);
    let d3 = c2 ^ keccak_rotate_left(c4, 1);
    let d4 = c3 ^ keccak_rotate_left(c0, 1);
    seq![
        state[0] ^ d0, state[1] ^ d1, state[2] ^ d2,
        state[3] ^ d3, state[4] ^ d4,
        state[5] ^ d0, state[6] ^ d1, state[7] ^ d2,
        state[8] ^ d3, state[9] ^ d4,
        state[10] ^ d0, state[11] ^ d1, state[12] ^ d2,
        state[13] ^ d3, state[14] ^ d4,
        state[15] ^ d0, state[16] ^ d1, state[17] ^ d2,
        state[18] ^ d3, state[19] ^ d4,
        state[20] ^ d0, state[21] ^ d1, state[22] ^ d2,
        state[23] ^ d3, state[24] ^ d4,
    ]
}

/// The combined rho and pi steps in `x + 5y` lane order.
pub open spec fn keccak_rho_pi(state: Seq<u64>) -> Seq<u64>
    recommends
        state.len() == 25,
{
    seq![
        state[0],
        keccak_rotate_left(state[6], 44),
        keccak_rotate_left(state[12], 43),
        keccak_rotate_left(state[18], 21),
        keccak_rotate_left(state[24], 14),
        keccak_rotate_left(state[3], 28),
        keccak_rotate_left(state[9], 20),
        keccak_rotate_left(state[10], 3),
        keccak_rotate_left(state[16], 45),
        keccak_rotate_left(state[22], 61),
        keccak_rotate_left(state[1], 1),
        keccak_rotate_left(state[7], 6),
        keccak_rotate_left(state[13], 25),
        keccak_rotate_left(state[19], 8),
        keccak_rotate_left(state[20], 18),
        keccak_rotate_left(state[4], 27),
        keccak_rotate_left(state[5], 36),
        keccak_rotate_left(state[11], 10),
        keccak_rotate_left(state[17], 15),
        keccak_rotate_left(state[23], 56),
        keccak_rotate_left(state[2], 62),
        keccak_rotate_left(state[8], 55),
        keccak_rotate_left(state[14], 39),
        keccak_rotate_left(state[15], 41),
        keccak_rotate_left(state[21], 2),
    ]
}

/// One Keccak-f[1600] round: theta, rho, pi, chi, then iota.
pub open spec fn keccak_round(state: Seq<u64>, round_constant: u64) -> Seq<u64>
    recommends
        state.len() == 25,
{
    let b = keccak_rho_pi(keccak_theta(state));
    seq![
        (b[0] ^ ((!b[1]) & b[2])) ^ round_constant,
        b[1] ^ ((!b[2]) & b[3]),
        b[2] ^ ((!b[3]) & b[4]),
        b[3] ^ ((!b[4]) & b[0]),
        b[4] ^ ((!b[0]) & b[1]),
        b[5] ^ ((!b[6]) & b[7]),
        b[6] ^ ((!b[7]) & b[8]),
        b[7] ^ ((!b[8]) & b[9]),
        b[8] ^ ((!b[9]) & b[5]),
        b[9] ^ ((!b[5]) & b[6]),
        b[10] ^ ((!b[11]) & b[12]),
        b[11] ^ ((!b[12]) & b[13]),
        b[12] ^ ((!b[13]) & b[14]),
        b[13] ^ ((!b[14]) & b[10]),
        b[14] ^ ((!b[10]) & b[11]),
        b[15] ^ ((!b[16]) & b[17]),
        b[16] ^ ((!b[17]) & b[18]),
        b[17] ^ ((!b[18]) & b[19]),
        b[18] ^ ((!b[19]) & b[15]),
        b[19] ^ ((!b[15]) & b[16]),
        b[20] ^ ((!b[21]) & b[22]),
        b[21] ^ ((!b[22]) & b[23]),
        b[22] ^ ((!b[23]) & b[24]),
        b[23] ^ ((!b[24]) & b[20]),
        b[24] ^ ((!b[20]) & b[21]),
    ]
}

/// The 24 `RC` values from FIPS 202, Algorithm 5.
pub open spec fn keccak_round_constants() -> Seq<u64> {
    seq![
        0x0000000000000001u64, 0x0000000000008082u64,
        0x800000000000808au64, 0x8000000080008000u64,
        0x000000000000808bu64, 0x0000000080000001u64,
        0x8000000080008081u64, 0x8000000000008009u64,
        0x000000000000008au64, 0x0000000000000088u64,
        0x0000000080008009u64, 0x000000008000000au64,
        0x000000008000808bu64, 0x800000000000008bu64,
        0x8000000000008089u64, 0x8000000000008003u64,
        0x8000000000008002u64, 0x8000000000000080u64,
        0x000000000000800au64, 0x800000008000000au64,
        0x8000000080008081u64, 0x8000000000008080u64,
        0x0000000080000001u64, 0x8000000080008008u64,
    ]
}

/// The first `count` rounds of Keccak-f[1600]
pub open spec fn keccak_rounds(state: Seq<u64>, count: nat) -> Seq<u64>
    recommends
        state.len() == 25,
        count <= 24,
    decreases count,
{
    if count == 0 {
        state
    } else {
        keccak_round(
            keccak_rounds(state, (count - 1) as nat),
            keccak_round_constants()[(count - 1) as int],
        )
    }
}

/// Keccak-f[1600] (Section 3.4)
pub open spec fn keccak_f1600(state: Seq<u64>) -> Seq<u64>
    recommends
        state.len() == 25,
{
    keccak_rounds(state, 24)
}

pub open spec fn keccak_zero_state() -> Seq<u64> {
    Seq::new(25, |i: int| 0u64)
}

/// The state after the first `blocks` blocks of `rate` bytes: each is added to
/// the state, followed by the permutation (Algorithm 8, Line 6).
pub open spec fn keccak_absorb_blocks(input: Seq<u8>, rate: nat, blocks: nat) -> Seq<u64>
    recommends
        0 < rate <= 200,
        blocks * rate <= input.len(),
    decreases blocks,
{
    if blocks == 0 {
        keccak_zero_state()
    } else {
        keccak_f1600(
            keccak_xor_bytes(
                keccak_absorb_blocks(input, rate, (blocks - 1) as nat),
                input.subrange(((blocks - 1) * rate) as int, (blocks * rate) as int),
                0,
                rate,
            ),
        )
    }
}

/// Adds the last block to the state: the rest of the message, the suffix byte,
/// and the last bit of the padding. The permutation has yet to follow.
pub open spec fn keccak_absorb_padding(
    state: Seq<u64>,
    remainder: Seq<u8>,
    rate: nat,
    suffix: u8,
) -> Seq<u64>
    recommends
        state.len() == 25,
        0 < rate <= 200,
        remainder.len() < rate,
{
    let absorbed = keccak_xor_bytes(state, remainder, 0, remainder.len() as nat);
    if remainder.len() == rate - 1 {
        keccak_xor_byte(absorbed, remainder.len() as u32, suffix | 0x80u8)
    } else {
        keccak_xor_byte(
            keccak_xor_byte(absorbed, remainder.len() as u32, suffix),
            (rate - 1) as u32,
            0x80u8,
        )
    }
}

/// The state after all blocks of the padded message have been added
pub open spec fn keccak_absorb_once(input: Seq<u8>, rate: nat, suffix: u8) -> Seq<u64>
    recommends
        0 < rate <= 200,
{
    let blocks = input.len() / rate;
    let consumed = blocks * rate;
    keccak_absorb_padding(
        keccak_absorb_blocks(input, rate, blocks),
        input.subrange(consumed as int, input.len() as int),
        rate,
        suffix,
    )
}

/// The first `count` bytes of the state
pub open spec fn keccak_state_prefix(state: Seq<u64>, count: nat) -> Seq<u8>
    recommends
        state.len() == 25,
        count <= 200,
{
    Seq::new(count, |i: int| { keccak_state_byte(state, i as u32) })
}

/// `length` bytes of output: `rate` bytes after each permutation (Algorithm 8,
/// Lines 7-10)
pub open spec fn keccak_squeeze_bytes(state: Seq<u64>, rate: nat, length: nat) -> Seq<u8>
    recommends
        0 < rate <= 200,
    decreases length,
{
    if length == 0 || rate == 0 {
        Seq::empty()
    } else {
        let next = keccak_f1600(state);
        if length < rate {
            keccak_state_prefix(next, length)
        } else {
            keccak_state_prefix(next, rate)
                + keccak_squeeze_bytes(next, rate, (length - rate) as nat)
        }
    }
}

} // verus!
