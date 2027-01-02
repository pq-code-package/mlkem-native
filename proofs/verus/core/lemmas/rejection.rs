// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Lemmas for the annotations of rejection sampling in sampling.rs.
//
// Algorithm 7 reads 3 bytes in each iteration. The code squeezes blocks of 168
// bytes, which are 56 iterations, and calls `rej_uniform` for each of them.
// Between the calls, only the accepted coefficients are determined: a native
// implementation may leave anything behind them.

use crate::assumptions::hol_light::*;
use crate::lemmas::bits::*;
use crate::lemmas::hash::*;
use crate::lemmas::polynomial::*;
use crate::lemmas::sponge::*;
use crate::specs::fips202::keccak::*;
use crate::specs::fips203::hash::XOF;
use crate::specs::fips203::sampling::*;
use vstd::prelude::*;

verus! {

// =============================================================================
// Algorithm 7 on a buffer
// =============================================================================

/// The coefficients that are sampled so far
pub(crate) open spec fn accepted(r: Seq<i16>, count: nat) -> Seq<int> {
    Seq::new(count, |i: int| r[i] as int)
}

/// `n` more iterations of the loop in Algorithm 7, which read `input`
pub(crate) open spec fn accept(a: Seq<int>, input: Seq<u8>, n: nat) -> Seq<int>
    decreases n,
{
    if n == 0 {
        a
    } else {
        let r = accept(a, input, (n - 1) as nat);
        if r.len() < 256 {
            sample_ntt_step(r, input.subrange(3 * n - 3, 3 * n as int))
        } else {
            r
        }
    }
}

pub(crate) open spec fn canonical(a: Seq<int>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> 0 <= #[trigger] a[i] < 3329
}

pub(crate) proof fn canonical_coefficients(r: Seq<i16>, count: nat)
    requires
        canonical(accepted(r, count)),
    ensures
        forall|i: int| 0 <= i < count ==> 0 <= #[trigger] r[i] < 3329,
{
    assert forall|i: int| 0 <= i < count implies 0 <= #[trigger] r[i] < 3329 by {
        assert(accepted(r, count)[i] == r[i]);
    }
}

pub(crate) proof fn accept_canonical(a: Seq<int>, input: Seq<u8>, n: nat)
    requires
        canonical(a),
    ensures
        canonical(accept(a, input, n)),
    decreases n,
{
    if n > 0 {
        accept_canonical(a, input, (n - 1) as nat);
    }
}

/// After 256 coefficients, further input doesn't matter.
proof fn accept_stable(a: Seq<int>, input: Seq<u8>, m: nat, n: nat)
    requires
        m <= n,
        accept(a, input, m).len() >= 256,
    ensures
        accept(a, input, n) == accept(a, input, m),
    decreases n,
{
    if m < n {
        accept_stable(a, input, m, (n - 1) as nat);
    }
}

// =============================================================================
// The portable implementation of `rej_uniform`
// =============================================================================

/// Verus needs this to see that `MLKEM_GEN_MATRIX_NBLOCKS` does not overflow.
pub(crate) broadcast proof fn mul_by_shifted_one(x: int)
    ensures
        #[trigger] (x * (1usize << 12)) == x * 4096,
{
    assert(1usize << 12 == 4096) by (bit_vector);
}

/// The two candidates in the three bytes at `pos`
pub(crate) open spec fn candidates_at(input: Seq<u8>, pos: int, val0: i16, val1: i16) -> bool {
    let (b0, b1, b2) = (input[pos], input[pos + 1], input[pos + 2]);
    &&& val0 == b0 + 256 * (b1 as int % 16)
    &&& val1 == b1 as int / 16 + 16 * b2
}

pub(crate) proof fn rej_uniform_candidates(input: Seq<u8>, pos: int, val0: i16, val1: i16)
    requires
        pos + 3 <= input.len(),
        ({
            let (b0, b1, b2) = (input[pos], input[pos + 1], input[pos + 2]);
            &&& val0 == ((b0 as u16 | ((b1 as u16) << 8)) & 0xFFF) as i16
            &&& val1 == (((b1 as u16 >> 4) | ((b2 as u16) << 4)) & 0xFFF) as i16
        }),
    ensures
        candidates_at(input, pos, val0, val1),
        0 <= val0,
        0 <= val1,
{
    let (b0, b1, b2) = (input[pos], input[pos + 1], input[pos + 2]);
    assert(((b0 as u16 | ((b1 as u16) << 8)) & 0xFFF) as i16 as int
        == b0 as int + 256 * (b1 as int % 16)) by (bit_vector);
    assert((((b1 as u16 >> 4) | ((b2 as u16) << 4)) & 0xFFF) as i16 as int
        == b1 as int / 16 + 16 * b2 as int) by (bit_vector);
}

/// One iteration of the loop: `val0` and `val1` are appended if they are less
/// than q and there is space.
pub(crate) proof fn rej_uniform_c_step(
    a: Seq<int>,
    input: Seq<u8>,
    pos: int,
    val0: i16,
    val1: i16,
    before: Seq<i16>,
    count: nat,
    after: Seq<i16>,
    new_count: nat,
)
    requires
        0 <= pos,
        pos % 3 == 0,
        pos + 3 <= input.len(),
        candidates_at(input, pos, val0, val1),
        before.len() == 256,
        count < 256,
        accepted(before, count) == accept(a, input, (pos / 3) as nat),
        ({
            let (r, n) = if val0 < 3329 {
                (before.update(count as int, val0), count + 1)
            } else {
                (before, count)
            };
            (after, new_count) == if n < 256 && val1 < 3329 {
                (r.update(n as int, val1), n + 1)
            } else {
                (r, n)
            }
        }),
    ensures
        accepted(after, new_count) == accept(a, input, ((pos + 3) / 3) as nat),
{
    let n = ((pos + 3) / 3) as nat;
    let C = input.subrange(3 * n - 3, 3 * n as int);
    assert(C[0] == input[pos] && C[1] == input[pos + 1] && C[2] == input[pos + 2]);
    assert(accepted(after, new_count) =~= sample_ntt_step(accepted(before, count), C));
}

/// The loop ends when all input is consumed, or when no further input matters.
pub(crate) proof fn rej_uniform_c_finish(a: Seq<int>, input: Seq<u8>, pos: int)
    requires
        0 <= pos,
        pos % 3 == 0,
        pos <= input.len(),
        accept(a, input, (pos / 3) as nat).len() >= 256 || input.len() < pos + 3,
    ensures
        accept(a, input, input.len() / 3) == accept(a, input, (pos / 3) as nat),
{
    if accept(a, input, (pos / 3) as nat).len() >= 256 {
        accept_stable(a, input, (pos / 3) as nat, input.len() / 3);
    }
}

// =============================================================================
// The native implementation of `rej_uniform`
// =============================================================================

/// The 12-bit words in `input`
spec fn candidates(input: Seq<u8>) -> Seq<nat> {
    Seq::new(2 * (input.len() / 3), |i: int| {
        let (b0, b1, b2) = (input[i / 2 * 3], input[i / 2 * 3 + 1], input[i / 2 * 3 + 2]);
        if i % 2 == 0 {
            b0 as nat + 256 * (b1 as nat % 16)
        } else {
            b1 as nat / 16 + 16 * b2 as nat
        }
    })
}

proof fn candidates_value(input: Seq<u8>)
    requires
        input.len() % 3 == 0,
    ensures
        num_of_wordlist(12, candidates(input)) == num_of_wordlist(8, bytelist(input)),
    decreases input.len(),
{
    let words = candidates(input);
    let bytes = bytelist(input);
    if input.len() > 0 {
        let rest = input.subrange(3, input.len() as int);
        candidates_value(rest);
        assert(words.drop_first().drop_first() =~= candidates(rest));
        assert(bytes.drop_first().drop_first().drop_first() =~= bytelist(rest));
        pow2_values();

        let (b0, b1, b2) = (input[0] as nat, input[1] as nat, input[2] as nat);
        let value = num_of_wordlist(12, candidates(rest));
        assert(words.drop_first()[0] == words[1]);
        assert(bytes.drop_first()[0] == b1);
        assert(bytes.drop_first().drop_first()[0] == b2);
        reveal_with_fuel(num_of_wordlist, 4);
        assert(num_of_wordlist(12, words) == words[0] + 4096 * (words[1] + 4096 * value));
        assert(num_of_wordlist(8, bytes) == b0 + 256 * (b1 + 256 * (b2 + 256 * value)));
    }
}

/// Algorithm 7 accepts the words smaller than q, but at most 256.
proof fn accept_is_filter(input: Seq<u8>, n: nat, small: spec_fn(nat) -> bool)
    requires
        3 * n <= input.len(),
        forall|v: nat| #[trigger] small(v) == (v < 3329),
    ensures
        ({
            let a = accept(seq![], input, n);
            let words = candidates(input).take(2 * n as int).filter(small);
            &&& a.len() == if words.len() <= 256 { words.len() } else { 256 }
            &&& forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == words[i]
        }),
    decreases n,
{
    reveal_with_fuel(Seq::filter, 3);
    let words = candidates(input);
    let k = 2 * n as int;
    if n > 0 {
        accept_is_filter(input, (n - 1) as nat, small);
        assert(words.take(k).drop_last() =~= words.take(k - 1));
        assert(words.take(k - 1).drop_last() =~= words.take(k - 2));
        assert((k - 2) / 2 == n - 1 && (k - 1) / 2 == n - 1);
    } else {
        assert(words.take(0) =~= Seq::empty());
    }
}

pub(crate) proof fn rej_uniform_native_refines(input: Seq<u8>, output: Seq<i16>, count: usize)
    requires
        input.len() % 12 == 0,
        rej_uniform_post(input, output, count),
    ensures
        accepted(output, count as nat) == accept(seq![], input, input.len() / 3),
{
    let words = candidates(input);
    let small = |v: nat| v < 3329;
    candidates_value(input);
    pow2_values();
    assert(8 * input.len() == 12 * words.len());
    accept_is_filter(input, input.len() / 3, small);
    assert(words.take(2 * (input.len() / 3) as int) =~= words);
    assert(wordlist(12, words));
    let all = words.filter(small);
    assert(all.len() > 256 ==> forall|i: int| 0 <= i < 256 ==> all.take(256)[i] == all[i]);
    assert(accepted(output, count as nat) =~= accept(seq![], input, input.len() / 3));
}

// =============================================================================
// Sampling from the stream
// =============================================================================

/// After 256 coefficients, the loop has ended.
proof fn loop_stable(B: Seq<u8>, m: nat, n: nat)
    requires
        m <= n,
        sample_ntt_loop(B, m).len() >= 256,
    ensures
        sample_ntt_loop(B, n) == sample_ntt_loop(B, m),
    decreases n,
{
    if m < n {
        loop_stable(B, m, (n - 1) as nat);
    }
}

/// `n` iterations after the first `m`, if `input` is the next part of the
/// stream, of which `length` bytes are known
proof fn loop_continues(B: Seq<u8>, m: nat, input: Seq<u8>, n: nat, length: nat)
    requires
        3 * n <= input.len(),
        3 * (m + n) <= length,
        input == XOF(B, length).subrange(3 * m as int, 3 * m as int + input.len()),
        3 * m + input.len() <= length,
    ensures
        sample_ntt_loop(B, m + n) == accept(sample_ntt_loop(B, m), input, n),
    decreases n,
{
    if n > 0 {
        let last = m + n;
        loop_continues(B, m, input, (n - 1) as nat, length);
        shake128_prefix(B, 3 * last, length);
        shake128_len(B, length);
        assert forall|i: int| 0 <= i < 3 * last implies
            XOF(B, 3 * last)[i] == #[trigger] XOF(B, length)[i] by {
            assert(XOF(B, length).subrange(0, 3 * last as int)[i] == XOF(B, length)[i]);
        }
        assert(XOF(B, 3 * last).subrange(3 * last - 3, 3 * last as int)
            =~= input.subrange(3 * n - 3, 3 * n as int));
        assert((last - 1) as nat == m + (n - 1) as nat);
    }
}

/// `ctx` is the state after squeezing `blocks` blocks, and `output[..count]` is
/// what Algorithm 7 accepts from them.
#[verifier::opaque]
pub(crate) open spec fn rej_state(
    B: Seq<u8>,
    ctx: Seq<u64>,
    blocks: nat,
    output: Seq<i16>,
    count: nat,
) -> bool {
    &&& ctx == keccak_permute_blocks(keccak_absorb_once(B, 168, 0x1f), blocks)
    &&& output.len() == 256
    &&& count <= 256
    &&& accepted(output, count) == sample_ntt_loop(B, 56 * blocks)
}

/// Before the first call of `rej_uniform`
pub(crate) proof fn rej_init(B: Seq<u8>, output: Seq<i16>)
    requires
        output.len() == 256,
    ensures
        rej_state(B, keccak_absorb_once(B, 168, 0x1f), 0, output, 0),
{
    reveal(rej_state);
    assert(accepted(output, 0) =~= seq![]);
}

/// The part of the stream that `n` blocks after the first `blocks` have
proof fn stream_blocks(B: Seq<u8>, blocks: nat, n: nat)
    ensures
        ({
            let absorbed = keccak_absorb_once(B, 168, 0x1f);
            let ctx = keccak_permute_blocks(absorbed, blocks);
            let buf = keccak_squeeze_blocks(ctx, 168, n);
            &&& keccak_permute_blocks(ctx, n) == keccak_permute_blocks(absorbed, blocks + n)
            &&& buf.len() == 168 * n
            &&& buf == XOF(B, 168 * (blocks + n)).skip(168 * blocks as int)
        }),
{
    let absorbed = keccak_absorb_once(B, 168, 0x1f);
    keccak_absorb_once_len(B, 168, 0x1f);
    keccak_permute_blocks_append(absorbed, blocks, n);
    shake128_blocks_append(B, blocks, n);
    shake128_len(B, 168 * blocks);
    shake128_len(B, 168 * (blocks + n));
    assert(keccak_squeeze_blocks(keccak_permute_blocks(absorbed, blocks), 168, n)
        =~= XOF(B, 168 * (blocks + n)).skip(168 * blocks as int));
}

/// A call of `rej_uniform` with `n` further blocks
pub(crate) proof fn rej_next(
    B: Seq<u8>,
    ctx: Seq<u64>,
    new_ctx: Seq<u64>,
    blocks: nat,
    n: nat,
    output: Seq<i16>,
    count: nat,
    buf: Seq<u8>,
    new_output: Seq<i16>,
    new_count: nat,
)
    requires
        rej_state(B, ctx, blocks, output, count),
        new_ctx == keccak_permute_blocks(ctx, n),
        buf == keccak_squeeze_blocks(ctx, 168, n),
        new_output.len() == 256,
        new_count <= 256,
        accepted(new_output, new_count) == accept(accepted(output, count), buf, buf.len() / 3),
    ensures
        rej_state(B, new_ctx, blocks + n, new_output, new_count),
{
    reveal(rej_state);
    stream_blocks(B, blocks, n);
    shake128_len(B, 168 * (blocks + n));
    assert(buf =~= XOF(B, 168 * (blocks + n)).subrange(168 * blocks as int, 168 * blocks as int
        + buf.len()));
    loop_continues(B, 56 * blocks, buf, 56 * n, 168 * (blocks + n));
}

/// Four-fold batched squeezing writes to the beginning of a longer buffer.
pub(crate) proof fn squeezed_prefix(ctx: Seq<u64>, blocks: nat, tail: Seq<u8>)
    requires
        ctx.len() == 25,
    ensures
        (keccak_squeeze_blocks(ctx, 168, blocks) + tail).subrange(0, blocks as int * 168)
            == keccak_squeeze_blocks(ctx, 168, blocks),
{
    keccak_squeeze_blocks_len(ctx, 168, blocks);
    assert((keccak_squeeze_blocks(ctx, 168, blocks) + tail).subrange(0, blocks as int * 168)
        =~= keccak_squeeze_blocks(ctx, 168, blocks));
}

proof fn permuted_len(state: Seq<u64>, blocks: nat)
    requires
        state.len() == 25,
    ensures
        keccak_permute_blocks(state, blocks).len() == 25,
    decreases blocks,
{
    if blocks > 0 {
        permuted_len(state, (blocks - 1) as nat);
        keccak_f1600_len(keccak_permute_blocks(state, (blocks - 1) as nat));
    }
}

/// A number of iterations after which the loop in Algorithm 7 has ended
pub(crate) open spec fn sample_ntt_limit(B: Seq<u8>) -> nat {
    choose|n: nat| #[trigger] sample_ntt_loop(B, n).len() == 256
}

/// The accepted coefficients are canonical. If there are fewer than 256, the
/// limit is not reached yet. Hence, the loops in the code terminate.
pub(crate) proof fn rej_state_bound(
    B: Seq<u8>,
    ctx: Seq<u64>,
    blocks: nat,
    output: Seq<i16>,
    count: nat,
)
    requires
        rej_state(B, ctx, blocks, output, count),
        SampleNTT_terminates(B),
    ensures
        ctx.len() == 25,
        count <= 256,
        output.len() == 256,
        forall|i: int| 0 <= i < count ==> 0 <= #[trigger] output[i] < 3329,
        count < 256 ==> blocks < sample_ntt_limit(B),
{
    reveal(rej_state);
    reveal(SampleNTT_terminates);
    keccak_absorb_once_len(B, 168, 0x1f);
    permuted_len(keccak_absorb_once(B, 168, 0x1f), blocks);
    loop_canonical(B, 56 * blocks);
    assert forall|i: int| 0 <= i < count implies 0 <= #[trigger] output[i] < 3329 by {
        assert(accepted(output, count)[i] == output[i]);
    }
    if sample_ntt_limit(B) <= 56 * blocks {
        loop_stable(B, sample_ntt_limit(B), 56 * blocks);
    }
}

proof fn loop_canonical(B: Seq<u8>, n: nat)
    ensures
        canonical(sample_ntt_loop(B, n)),
    decreases n,
{
    if n > 0 {
        loop_canonical(B, (n - 1) as nat);
    }
}

/// With 256 coefficients, sampling is done.
pub(crate) proof fn rej_finish(
    B: Seq<u8>,
    ctx: Seq<u64>,
    blocks: nat,
    output: Seq<i16>,
    count: nat,
)
    requires
        rej_state(B, ctx, blocks, output, count),
        SampleNTT_terminates(B),
        256 <= count,
    ensures
        polynomial_from_i16(output) == SampleNTT(B),
        forall|i: int| 0 <= i < 256 ==> 0 <= #[trigger] output[i] < 3329,
{
    rej_state_bound(B, ctx, blocks, output, count);
    reveal(rej_state);
    reveal(SampleNTT_terminates);
    reveal(SampleNTT);
    let (m, n) = (sample_ntt_limit(B), 56 * blocks);
    if m <= n {
        loop_stable(B, m, n);
    } else {
        loop_stable(B, n, m);
    }
    assert forall|i: int| 0 <= i < 256 implies
        #[trigger] polynomial_from_i16(output).coefficients[i] == SampleNTT(B).coefficients[i] by {
        assert(accepted(output, count)[i] == output[i]);
    }
    assert(polynomial_from_i16(output).coefficients =~= SampleNTT(B).coefficients);
}

} // verus!
