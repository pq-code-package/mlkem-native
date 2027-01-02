// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// ByteEncode_d and ByteDecode_d, block by block. Each block consists of whole
// bytes. In a block, the bytes and the d-bit integers they encode are digits of
// the same number, to the bases 2^8 and 2^d.

use crate::assumptions::hol_light::{bytelist, num_of_wordlist, wordlist};
use crate::lemmas::bits::*;
use crate::specs::algebra::*;
use crate::specs::fips203::encoding::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

// =============================================================================
// Encoding
// =============================================================================

pub(crate) proof fn encode_len(F: Seq<int>, d: nat)
    requires
        F.len() == 256,
    ensures
        ByteEncode_d(F, d).len() == 32 * d,
{
    assert(256 * d == 8 * (32 * d)) by (nonlinear_arith);
}

/// Byte `m` of the encoding has 8 consecutive bits of the integers.
pub(crate) proof fn encode_byte(F: Seq<int>, d: nat, m: int, x: u8)
    requires
        0 < d,
        0 <= m,
        8 * m + 8 <= F.len() * d,
        forall|j: int| 0 <= j < 8 ==> #[trigger] int_bit(x as int, j as nat)
            == int_bit(F[(8 * m + j) / d as int], ((8 * m + j) % d as int) as nat),
    ensures
        m < ByteEncode_d(F, d).len(),
        ByteEncode_d(F, d)[m] == x,
{
    let b = Seq::new(F.len() * d, |k: int| int_bit(F[k / d as int], (k % d as int) as nat));
    pow2_values();
    bits_of_int(x as int, 8);
    assert(b.subrange(8 * m, 8 * m + 8) =~= low_bits(x as int, 8));
}

/// `t` are the integers from index `start` on; `block` are the bytes from
/// index `offset` on.
pub(crate) proof fn encode_block(
    F: Seq<int>,
    d: nat,
    start: int,
    t: Seq<nat>,
    offset: int,
    block: Seq<u8>,
)
    requires
        0 < d,
        0 <= start,
        start + t.len() <= F.len(),
        start * d == 8 * offset,
        t.len() * d == 8 * block.len(),
        forall|k: int| 0 <= k < t.len() ==> #[trigger] t[k] == F[start + k],
        wordlist(d, t),
        num_of_wordlist(d, t) == num_of_wordlist(8, bytelist(block)),
    ensures
        offset + block.len() <= ByteEncode_d(F, d).len(),
        forall|m: int| 0 <= m < block.len() ==>
            #[trigger] ByteEncode_d(F, d)[offset + m] == block[m],
{
    let w = d as int;
    assert((start + t.len()) * w <= F.len() * w) by (nonlinear_arith)
        requires
            start + t.len() <= F.len(),
            0 < w,
    ;
    assert((start + t.len()) * w == start * w + t.len() * w) by (nonlinear_arith);
    assert forall|m: int| 0 <= m < block.len() implies
        #[trigger] ByteEncode_d(F, d)[offset + m] == block[m] by {
        assert forall|j: int| 0 <= j < 8 implies
            #[trigger] int_bit(block[m] as int, j as nat) == int_bit(
                F[(8 * (offset + m) + j) / w],
                ((8 * (offset + m) + j) % w) as nat,
            ) by {
            let k = 8 * m + j;
            bytelist_wordlist(block);
            wordlist_bit(8, bytelist(block), k as nat);
            assert(bytelist(block)[m] == block[m]);
            wordlist_bit(d, t, k as nat);
            shifted_index(start, k, w);
        }
        encode_byte(F, d, offset + m, block[m]);
    }
}

proof fn shifted_index(start: int, k: int, d: int)
    requires
        0 < d,
    ensures
        (start * d + k) / d == start + k / d,
        (start * d + k) % d == k % d,
{
    lemma_hoist_over_denominator(k, start, d as nat);
    lemma_mod_multiples_vanish(start, k, d);
    assert(d * start == start * d) by (nonlinear_arith);
}

// =============================================================================
// Decoding
// =============================================================================

/// The integer that ByteDecode_d reads at index `i`, before the reduction by m
pub(crate) open spec fn decoded_int(B: Seq<u8>, d: nat, i: int) -> int {
    bits_to_int(BytesToBits(B).subrange(i * d, i * d + d))
}

proof fn decoded_int_range(B: Seq<u8>, d: nat, i: int)
    requires
        B.len() == 32 * d,
        0 <= i < 256,
    ensures
        0 <= decoded_int(B, d, i) < pow2(d),
        0 <= i * d,
        i * d + d <= 8 * B.len(),
        forall|j: nat| j < d ==> #[trigger] int_bit(decoded_int(B, d, i), j)
            == BytesToBits(B)[i * d + j],
{
    let b = BytesToBits(B);
    assert(0 <= i * d && i * d + d <= 256 * d) by (nonlinear_arith)
        requires
            0 <= i < 256,
            0 <= d,
    ;
    bits_to_int_bits(b.subrange(i * d, i * d + d));
}

/// The reduction by m = 2^d has no effect.
pub(crate) proof fn decode_is_exact(B: Seq<u8>, d: nat, i: int)
    requires
        B.len() == 32 * d,
        d <= 12,
        0 <= i < 256,
    ensures
        0 <= decoded_int(B, d, i) < pow2(d),
        ByteDecode_d(B, d)[i] == if d < 12 {
            decoded_int(B, d, i)
        } else {
            decoded_int(B, d, i) % 3329
        },
{
    decoded_int_range(B, d, i);
    if d < 12 {
        lemma_small_mod(decoded_int(B, d, i) as nat, pow2(d));
    }
}

/// `t` are the integers from index `start` on if they have the same number as
/// the bytes from index `offset` on.
pub(crate) proof fn decode_block(B: Seq<u8>, d: nat, start: int, t: Seq<nat>, offset: int)
    requires
        0 < d,
        B.len() == 32 * d,
        0 <= start,
        start + t.len() <= 256,
        start * d == 8 * offset,
        t.len() * d % 8 == 0,
        wordlist(d, t),
        num_of_wordlist(d, t) == num_of_wordlist(
            8,
            bytelist(B.subrange(offset, offset + t.len() * d / 8)),
        ),
    ensures
        forall|k: int| 0 <= k < t.len() ==> #[trigger] decoded_int(B, d, start + k) == t[k],
{
    let w = d as int;
    let block = B.subrange(offset, offset + t.len() * d / 8);
    assert((start + t.len()) * w <= 256 * w) by (nonlinear_arith)
        requires
            start + t.len() <= 256,
            0 < w,
    ;
    assert((start + t.len()) * w == start * w + t.len() * w) by (nonlinear_arith);
    assert(0 <= start * w) by (nonlinear_arith)
        requires
            0 <= start,
            0 < w,
    ;
    assert forall|k: int| 0 <= k < t.len() implies
        #[trigger] decoded_int(B, d, start + k) == t[k] by {
        let i = start + k;
        decoded_int_range(B, d, i);
        assert forall|j: nat| j < d implies
            #[trigger] int_bit(decoded_int(B, d, i), j) == int_bit(t[k] as int, j) by {
            let n = k * w + j;
            assert(i * w == start * w + k * w) by (nonlinear_arith)
                requires
                    i == start + k,
            ;
            assert(0 <= k * w && k * w + w <= t.len() * w) by (nonlinear_arith)
                requires
                    0 <= k < t.len(),
                    0 < w,
            ;
            shifted_index(k, j as int, w);
            lemma_small_mod(j, d);
            lemma_basic_div(j as int, w);
            wordlist_bit(d, t, n as nat);
            bytelist_wordlist(block);
            wordlist_bit(8, bytelist(block), n as nat);
            assert(bytelist(block)[n / 8] == block[n / 8]);
            assert((i * w + j) / 8 == offset + n / 8 && (i * w + j) % 8 == n % 8);
        }
        assert(t[k] < pow2(d));
        same_bits(decoded_int(B, d, i), t[k] as int, d);
    }
}

/// All integers and all bytes have the same number.
pub(crate) proof fn decode_wordlist(B: Seq<u8>, d: nat)
    requires
        0 < d,
        B.len() == 32 * d,
    ensures
        ({
            let l = Seq::new(256, |i: int| decoded_int(B, d, i) as nat);
            &&& wordlist(d, l)
            &&& num_of_wordlist(d, l) == num_of_wordlist(8, bytelist(B))
            &&& forall|i: int| 0 <= i < 256 ==> #[trigger] l[i] == decoded_int(B, d, i)
        }),
{
    let l = Seq::new(256, |i: int| decoded_int(B, d, i) as nat);
    assert forall|i: int| 0 <= i < 256 implies #[trigger] l[i] < pow2(d)
        && l[i] == decoded_int(B, d, i) by {
        decoded_int_range(B, d, i);
    }
    let n = 256 * d;
    bytelist_wordlist(B);
    wordlist_bound(8, bytelist(B));
    wordlist_bound(d, l);
    assert forall|k: nat| k < n implies #[trigger] int_bit(num_of_wordlist(d, l) as int, k)
        == int_bit(num_of_wordlist(8, bytelist(B)) as int, k) by {
        let i = k as int / d as int;
        wordlist_bit(d, l, k);
        wordlist_bit(8, bytelist(B), k);
        assert(bytelist(B)[k as int / 8] == B[k as int / 8]);
        lemma_fundamental_div_mod(k as int, d as int);
        assert(d * i == i * d) by (nonlinear_arith);
        decoded_int_range(B, d, i);
        assert(int_bit(decoded_int(B, d, i), k % d) == BytesToBits(B)[i * d + k % d]);
    }
    same_bits(
        num_of_wordlist(d, l) as int,
        num_of_wordlist(8, bytelist(B)) as int,
        n,
    );
}

// =============================================================================
// Vectors
// =============================================================================

/// Element `k` of a concatenation of elements with `width` bytes each
pub(crate) proof fn flatten_element(s: Seq<Seq<u8>>, width: nat, k: int)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i].len() == width,
        0 <= k <= s.len(),
    ensures
        s.flatten().len() == s.len() * width,
        k < s.len() ==> k * width + width <= s.len() * width
            && s.flatten().subrange(k * width, k * width + width) == s[k],
    decreases s.len(),
{
    if s.len() == 0 {
        assert(0 * width == 0) by (nonlinear_arith);
    } else {
        let rest = s.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i].len() == width by {
            assert(rest[i] == s[i + 1]);
        }
        assert(s[0].len() == width);
        assert(s.len() * width == width + rest.len() * width) by (nonlinear_arith)
            requires
                s.len() == rest.len() + 1,
        ;
        if k == 0 {
            flatten_element(rest, width, 0);
            assert(0 * width == 0) by (nonlinear_arith);
            assert(s.flatten().subrange(0, width as int) =~= s[0]);
        } else {
            flatten_element(rest, width, k - 1);
            if k < s.len() {
                let at = (k - 1) * width;
                assert(k * width == width + at && 0 <= at) by (nonlinear_arith)
                    requires
                        at == (k - 1) * width,
                        0 < k,
                ;
                assert(s.flatten().subrange(k * width, k * width + width)
                    =~= rest.flatten().subrange(at, at + width));
            }
        }
    }
}

/// Element `k` of an encoded vector
pub(crate) proof fn encode_vector_element(F: Seq<Seq<int>>, d: nat, k: int)
    requires
        forall|i: int| 0 <= i < F.len() ==> #[trigger] F[i].len() == 256,
        0 <= k <= F.len(),
    ensures
        encode_vector(F, d).len() == F.len() * (32 * d),
        k < F.len() ==> k * (32 * d) + 32 * d <= F.len() * (32 * d)
            && encode_vector(F, d).subrange(k * (32 * d), k * (32 * d) + 32 * d)
                == ByteEncode_d(F[k], d),
{
    let s = F.map_values(|f: Seq<int>| ByteEncode_d(f, d));
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] s[i].len() == 32 * d by {
        encode_len(F[i], d);
    }
    flatten_element(s, 32 * d, k);
}

} // verus!
