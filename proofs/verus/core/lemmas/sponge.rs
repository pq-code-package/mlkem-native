// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The Keccak sponge: absorbing, padding and squeezing in blocks.

use crate::specs::fips202::keccak::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::prelude::*;

verus! {

// =============================================================================
// Length of the state
// =============================================================================

pub(crate) proof fn keccak_xor_bytes_len(
    state: Seq<u64>,
    input: Seq<u8>,
    offset: nat,
    count: nat,
)
    ensures
        keccak_xor_bytes(state, input, offset, count).len() == state.len(),
    decreases count,
{
    if count > 0 {
        keccak_xor_bytes_len(state, input, offset, (count - 1) as nat);
    }
}

pub(crate) proof fn keccak_rounds_len(state: Seq<u64>, count: nat)
    requires
        state.len() == 25,
    ensures
        keccak_rounds(state, count).len() == 25,
{
}

/// For `keccakf1600_permute_c`, whose proof cannot unfold a round itself
pub(crate) proof fn keccak_rounds_step(state: Seq<u64>, count: nat)
    ensures
        keccak_round(keccak_rounds(state, count), keccak_round_constants()[count as int])
            == keccak_rounds(state, count + 1),
{
}

pub(crate) proof fn keccak_f1600_len(state: Seq<u64>)
    requires
        state.len() == 25,
    ensures
        keccak_f1600(state).len() == 25,
{
    keccak_rounds_len(state, 24);
}

pub(crate) proof fn keccak_absorb_blocks_len(input: Seq<u8>, rate: nat, blocks: nat)
    ensures
        keccak_absorb_blocks(input, rate, blocks).len() == 25,
    decreases blocks,
{
    if blocks > 0 {
        let previous = (blocks - 1) as nat;
        let block = input.subrange((previous * rate) as int, (blocks * rate) as int);
        let state = keccak_absorb_blocks(input, rate, previous);
        keccak_absorb_blocks_len(input, rate, previous);
        keccak_xor_bytes_len(state, block, 0, rate);
        keccak_f1600_len(keccak_xor_bytes(state, block, 0, rate));
    }
}

pub(crate) proof fn keccak_absorb_once_len(input: Seq<u8>, rate: nat, suffix: u8)
    ensures
        keccak_absorb_once(input, rate, suffix).len() == 25,
{
    let blocks = input.len() / rate;
    let rest = input.subrange((blocks * rate) as int, input.len() as int);
    let state = keccak_absorb_blocks(input, rate, blocks);
    keccak_absorb_blocks_len(input, rate, blocks);
    keccak_xor_bytes_len(state, rest, 0, rest.len());
}

// =============================================================================
// Bytes of the state
// =============================================================================

/// Replace the first `count` output bytes with a state byte range.
pub(crate) open spec fn keccak_extract_bytes(
    initial: Seq<u8>,
    state: Seq<u64>,
    offset: nat,
    count: nat,
) -> Seq<u8> {
    Seq::new(initial.len(), |i: int| {
        if 0 <= i < count {
            keccak_state_byte(state, (offset + i as nat) as u32)
        } else {
            initial[i]
        }
    })
}

pub(crate) proof fn keccak_extract_bytes_init(initial: Seq<u8>, state: Seq<u64>, offset: nat)
    ensures
        keccak_extract_bytes(initial, state, offset, 0) == initial,
{
    assert(keccak_extract_bytes(initial, state, offset, 0) =~= initial);
}

pub(crate) proof fn keccak_extract_bytes_step(
    before: Seq<u8>,
    after: Seq<u8>,
    initial: Seq<u8>,
    state: Seq<u64>,
    offset: nat,
    count: nat,
)
    requires
        count < initial.len(),
        before == keccak_extract_bytes(initial, state, offset, count),
        after == before.update(
            count as int,
            keccak_state_byte(state, (offset + count) as u32),
        ),
    ensures
        after == keccak_extract_bytes(initial, state, offset, count + 1),
{
    assert(after =~= keccak_extract_bytes(initial, state, offset, count + 1));
}

/// Four states, one after the other
pub(crate) open spec fn keccak_absorb_once_x4(
    input0: Seq<u8>,
    input1: Seq<u8>,
    input2: Seq<u8>,
    input3: Seq<u8>,
    rate: nat,
    suffix: u8,
) -> Seq<u64> {
    keccak_absorb_once(input0, rate, suffix) + keccak_absorb_once(input1, rate, suffix)
        + keccak_absorb_once(input2, rate, suffix) + keccak_absorb_once(input3, rate, suffix)
}

// =============================================================================
// Squeezing
// =============================================================================

/// State after `blocks` successive Keccak-f permutations.
pub(crate) open spec fn keccak_permute_blocks(state: Seq<u64>, blocks: nat) -> Seq<u64>
    decreases blocks,
{
    if blocks == 0 {
        state
    } else {
        keccak_f1600(keccak_permute_blocks(state, (blocks - 1) as nat))
    }
}

pub(crate) proof fn keccak_permute_blocks_append(state: Seq<u64>, first: nat, second: nat)
    ensures
        keccak_permute_blocks(state, first + second)
            == keccak_permute_blocks(keccak_permute_blocks(state, first), second),
    decreases second,
{
    if second > 0 {
        keccak_permute_blocks_append(state, first, (second - 1) as nat);
        assert((first + second - 1) as nat == first + (second - 1) as nat);
    }
}

/// Complete rate-sized output blocks produced from an absorbed state.
pub(crate) open spec fn keccak_squeeze_blocks(state: Seq<u64>, rate: nat, blocks: nat) -> Seq<u8>
    decreases blocks,
{
    if blocks == 0 {
        Seq::empty()
    } else {
        keccak_squeeze_blocks(state, rate, (blocks - 1) as nat)
            + keccak_state_prefix(keccak_permute_blocks(state, blocks), rate)
    }
}

/// Byte `i` of the output, no matter how much is squeezed
pub(crate) open spec fn squeezed_byte(state: Seq<u64>, rate: nat, i: int) -> u8 {
    keccak_state_byte(
        keccak_permute_blocks(state, (i / rate as int + 1) as nat),
        (i % rate as int) as u32,
    )
}

pub(crate) open spec fn is_squeezed(out: Seq<u8>, state: Seq<u64>, rate: nat) -> bool {
    forall|i: int| 0 <= i < out.len() ==> #[trigger] out[i] == squeezed_byte(state, rate, i)
}

pub(crate) proof fn keccak_squeeze_bytes_len(state: Seq<u64>, rate: nat, length: nat)
    requires
        0 < rate,
    ensures
        keccak_squeeze_bytes(state, rate, length).len() == length,
        is_squeezed(keccak_squeeze_bytes(state, rate, length), state, rate),
    decreases length,
{
    let out = keccak_squeeze_bytes(state, rate, length);
    let next = keccak_f1600(state);
    reveal_with_fuel(keccak_permute_blocks, 2);
    if length >= rate {
        keccak_squeeze_bytes_len(next, rate, (length - rate) as nat);
    }
    assert forall|i: int| 0 <= i < length implies #[trigger] out[i]
        == squeezed_byte(state, rate, i) by {
        if i < rate {
            lemma_fundamental_div_mod_converse(i, rate as int, 0, i);
        } else {
            let tail = keccak_squeeze_bytes(next, rate, (length - rate) as nat);
            let q = (i - rate) / rate as int;
            let r = (i - rate) % rate as int;
            assert(out[i] == tail[i - rate]);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i - rate, rate as int);
            vstd::arithmetic::div_mod::lemma_mod_bound(i - rate, rate as int);
            vstd::arithmetic::div_mod::lemma_div_pos_is_pos(i - rate, rate as int);
            assert(i == (q + 1) * rate + r) by (nonlinear_arith)
                requires
                    i - rate == rate * q + r,
            ;
            lemma_fundamental_div_mod_converse(i, rate as int, q + 1, r);
            keccak_permute_blocks_append(state, 1, (q + 1) as nat);
        }
    }
}

pub(crate) proof fn keccak_squeeze_blocks_len(state: Seq<u64>, rate: nat, blocks: nat)
    requires
        0 < rate,
    ensures
        keccak_squeeze_blocks(state, rate, blocks).len() == blocks * rate,
        is_squeezed(keccak_squeeze_blocks(state, rate, blocks), state, rate),
    decreases blocks,
{
    if blocks == 0 {
        assert(blocks * rate == 0) by (nonlinear_arith)
            requires
                blocks == 0,
        ;
    } else {
        let previous = (blocks - 1) as nat;
        let out = keccak_squeeze_blocks(state, rate, blocks);
        keccak_squeeze_blocks_len(state, rate, previous);
        assert(blocks * rate == previous * rate + rate) by (nonlinear_arith)
            requires
                blocks == previous + 1,
        ;
        assert forall|i: int| 0 <= i < out.len() implies #[trigger] out[i]
            == squeezed_byte(state, rate, i) by {
            if i >= previous * rate {
                lemma_fundamental_div_mod_converse(
                    i, rate as int, previous as int, i - previous * rate,
                );
            } else {
                assert(out[i] == keccak_squeeze_blocks(state, rate, previous)[i]);
            }
        }
    }
}

/// Requesting more output bytes preserves the complete shorter output.
pub(crate) proof fn keccak_squeeze_bytes_prefix(state: Seq<u64>, rate: nat, short: nat, long: nat)
    requires
        0 < rate,
        short <= long,
    ensures
        keccak_squeeze_bytes(state, rate, long).subrange(0, short as int)
            == keccak_squeeze_bytes(state, rate, short),
{
    keccak_squeeze_bytes_len(state, rate, short);
    keccak_squeeze_bytes_len(state, rate, long);
    assert(keccak_squeeze_bytes(state, rate, long).subrange(0, short as int)
        =~= keccak_squeeze_bytes(state, rate, short));
}

/// Whole blocks are a prefix of the output.
pub(crate) proof fn keccak_squeeze_bytes_blocks(
    state: Seq<u64>,
    rate: nat,
    blocks: nat,
    rest: nat,
)
    requires
        0 < rate,
        rest < rate,
    ensures
        keccak_squeeze_bytes(state, rate, blocks * rate + rest)
            == keccak_squeeze_blocks(state, rate, blocks) + keccak_state_prefix(
            keccak_permute_blocks(state, blocks + 1),
            rest,
        ),
{
    let out = keccak_squeeze_bytes(state, rate, blocks * rate + rest);
    let parts = keccak_squeeze_blocks(state, rate, blocks) + keccak_state_prefix(
        keccak_permute_blocks(state, blocks + 1),
        rest,
    );
    keccak_squeeze_bytes_len(state, rate, blocks * rate + rest);
    keccak_squeeze_blocks_len(state, rate, blocks);
    assert forall|i: int| 0 <= i < out.len() implies #[trigger] out[i] == parts[i] by {
        if i >= blocks * rate {
            lemma_fundamental_div_mod_converse(i, rate as int, blocks as int, i - blocks * rate);
        } else {
            assert(parts[i] == keccak_squeeze_blocks(state, rate, blocks)[i]);
        }
    }
    assert(out =~= parts);
}

pub(crate) proof fn keccak_squeeze_blocks_append(
    state: Seq<u64>,
    rate: nat,
    first: nat,
    second: nat,
)
    ensures
        keccak_squeeze_blocks(state, rate, first + second)
            == keccak_squeeze_blocks(state, rate, first) + keccak_squeeze_blocks(
            keccak_permute_blocks(state, first),
            rate,
            second,
        ),
    decreases second,
{
    let left = keccak_squeeze_blocks(state, rate, first);
    if second == 0 {
        assert(left + Seq::<u8>::empty() =~= left);
    } else {
        let middle = keccak_permute_blocks(state, first);
        let n = (second - 1) as nat;
        keccak_squeeze_blocks_append(state, rate, first, n);
        keccak_permute_blocks_append(state, first, second);
        assert((first + second - 1) as nat == first + n);
        let last = keccak_state_prefix(keccak_permute_blocks(middle, second), rate);
        assert((left + keccak_squeeze_blocks(middle, rate, n)) + last
            =~= left + (keccak_squeeze_blocks(middle, rate, n) + last));
    }
}

} // verus!
