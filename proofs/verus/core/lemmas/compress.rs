// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Lemmas for the annotations of compress.rs: compression of a coefficient, and
// one iteration of each loop, which handles a block of whole bytes.

use crate::assumptions::hol_light::{bytelist, num_of_wordlist, wordlist};
use crate::lemmas::bits::*;
use crate::lemmas::packing::*;
use crate::lemmas::views::*;
use crate::poly::Poly;
use crate::specs::algebra::*;
use crate::specs::fips203::encoding::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
use vstd::compute::RangeAll;
use vstd::prelude::*;

verus! {

// =============================================================================
// One coefficient
// =============================================================================

/// Rounding by an addition before the division
pub(crate) proof fn round_div_by_addition(numerator: int, denominator: int)
    requires
        0 < denominator,
    ensures
        round_div(numerator, denominator) == (numerator + denominator / 2) / denominator,
{
    let a = numerator + denominator / 2;
    let (q, r) = (a / denominator, a % denominator);
    lemma_fundamental_div_mod(a, denominator);
    let rest = 2 * r + denominator % 2;
    assert(2 * numerator + denominator == q * (2 * denominator) + rest) by (nonlinear_arith)
        requires
            a == numerator + denominator / 2,
            a == denominator * q + r,
            rest == 2 * r + denominator % 2,
    ;
    lemma_fundamental_div_mod_converse(2 * numerator + denominator, 2 * denominator, q, rest);
}

/// Compress_d by a multiplication, modulo `wrap`, and a shift
spec fn compress_ok(v: int, factor: int, shift: int, wrap: int, modulus: int) -> bool {
    ((v * factor + shift / 2) % wrap) / shift % modulus
        == round_div(modulus * v, 3329) % modulus
}

/// `compress_ok` for the constants in the code
spec fn all_compress_ok(v: int) -> bool {
    v < 3329 ==> {
        &&& compress_ok(v, 1290168, 0x8000_0000, 0x1_0000_0000, 2)
        &&& compress_ok(v, 1290160, 0x1000_0000, 0x1_0000_0000, 16)
        &&& compress_ok(v, 1290176, 0x800_0000, 0x1_0000_0000, 32)
        &&& compress_ok(v, 2642263040, 0x2_0000_0000, 0x1_0000_0000_0000_0000, 1024)
        &&& compress_ok(v, 5284526080, 0x2_0000_0000, 0x1_0000_0000_0000_0000, 2048)
    }
}

/// By computation for each `v`
proof fn compress_by_shift(v: int)
    requires
        0 <= v < 3329,
    ensures
        all_compress_ok(v),
{
    hide(all_compress_ok);
    let row = |i: int| (0..64int).all_spec(|j: int| all_compress_ok(64 * i + j));
    assert((0..53int).all_spec(|i: int| (0..64int).all_spec(|j: int| all_compress_ok(64 * i + j))))
        by (compute_only);
    vstd::compute::all_spec_ensures(0..53int, row);
    assert(row(v / 64));
    let cell = |j: int| all_compress_ok(64 * (v / 64) + j);
    vstd::compute::all_spec_ensures(0..64int, cell);
    assert(cell(v % 64));
}

pub(crate) proof fn scalar_compress_d1_refines(u: i16, result: u8)
    requires
        0 <= u < 3329,
        result == (((u as u32 * 1290168) as u32).wrapping_add(1u32 << 30) >> 31) as u8,
    ensures
        result as int == Compress_d(zq(u as int), 1),
        result < 2,
{
    compress_by_shift(u as int);
    pow2_values();
    let x = ((u as u32 * 1290168) as u32).wrapping_add(1u32 << 30);
    assert(1u32 << 30 == 1073741824) by (bit_vector);
    assert(x >> 31 == x / 2147483648 && x / 2147483648 < 2) by (bit_vector);
}

pub(crate) proof fn scalar_compress_d4_refines(u: i16, result: u8)
    requires
        0 <= u < 3329,
        result == (((u as u32 * 1290160) as u32).wrapping_add(1u32 << 27) >> 28) as u8,
    ensures
        result as int == Compress_d(zq(u as int), 4),
        result < 16,
{
    compress_by_shift(u as int);
    pow2_values();
    let x = ((u as u32 * 1290160) as u32).wrapping_add(1u32 << 27);
    assert(1u32 << 27 == 134217728) by (bit_vector);
    assert(x >> 28 == x / 268435456 && x / 268435456 < 16) by (bit_vector);
}

pub(crate) proof fn scalar_compress_d5_refines(u: i16, result: u8)
    requires
        0 <= u < 3329,
        result == (((u as u32 * 1290176) as u32).wrapping_add(1u32 << 26) >> 27) as u8,
    ensures
        result as int == Compress_d(zq(u as int), 5),
        result < 32,
{
    compress_by_shift(u as int);
    pow2_values();
    let x = ((u as u32 * 1290176) as u32).wrapping_add(1u32 << 26);
    assert(1u32 << 26 == 67108864) by (bit_vector);
    assert(x >> 27 == x / 134217728 && x / 134217728 < 32) by (bit_vector);
}

pub(crate) proof fn scalar_compress_d10_refines(u: i16, result: u16)
    requires
        0 <= u < 3329,
        result == ((((u as u64 * 2642263040 + 0x1_0000_0000) as u64) >> 33) & 0x3FF) as u16,
    ensures
        result as int == Compress_d(zq(u as int), 10),
        result < 1024,
{
    compress_by_shift(u as int);
    pow2_values();
    let x = (u as u64 * 2642263040 + 0x1_0000_0000) as u64;
    assert((x >> 33) & 0x3FF == x / 0x2_0000_0000 % 1024) by (bit_vector);
}

pub(crate) proof fn scalar_compress_d11_refines(u: i16, result: u16)
    requires
        0 <= u < 3329,
        result == ((((u as u64 * 5284526080 + 0x1_0000_0000) as u64) >> 33) & 0x7FF) as u16,
    ensures
        result as int == Compress_d(zq(u as int), 11),
        result < 2048,
{
    compress_by_shift(u as int);
    pow2_values();
    let x = (u as u64 * 5284526080 + 0x1_0000_0000) as u64;
    assert((x >> 33) & 0x7FF == x / 0x2_0000_0000 % 2048) by (bit_vector);
}

pub(crate) proof fn scalar_decompress_refines(y: int, d: nat, result: i16)
    requires
        d == 4 || d == 5 || d == 10 || d == 11,
        0 <= y < pow2(d),
        result as int == (y * 3329 + pow2((d - 1) as nat)) / pow2(d) as int,
    ensures
        zq(result as int) == Decompress_d(y, d),
        0 <= result < 3329,
{
    pow2_values();
    round_div_by_addition(3329 * y, pow2(d) as int);
}

// =============================================================================
// Loops that encode
// =============================================================================

/// The first `bytes` bytes of ByteEncode_d(F) are written.
pub(crate) open spec fn encode_progress(output: Seq<u8>, F: Seq<int>, d: nat, bytes: int) -> bool {
    &&& F.len() == 256
    &&& output.len() == 32 * d
    &&& forall|m: int| 0 <= m < bytes ==> #[trigger] output[m] == ByteEncode_d(F, d)[m]
}

pub(crate) open spec fn compress_progress(output: Seq<u8>, p: Poly, d: nat, bytes: int) -> bool {
    encode_progress(output, compress_polynomial(poly_view(p), d), d, bytes)
}

pub(crate) proof fn compress_progress_init(output: Seq<u8>, p: Poly, d: nat)
    requires
        output.len() == 32 * d,
    ensures
        compress_progress(output, p, d, 0),
{
}

pub(crate) proof fn encode_progress_refines(output: Seq<u8>, F: Seq<int>, d: nat)
    requires
        encode_progress(output, F, d, 32 * d as int),
    ensures
        output == ByteEncode_d(F, d),
{
    encode_len(F, d);
    assert(output =~= ByteEncode_d(F, d));
}

pub(crate) proof fn compress_progress_refines(output: Seq<u8>, p: Poly, d: nat)
    requires
        compress_progress(output, p, d, 32 * d as int),
    ensures
        output == ByteEncode_d(compress_polynomial(poly_view(p), d), d),
{
    encode_progress_refines(output, compress_polynomial(poly_view(p), d), d);
}

/// The integers `t` from index `start` on are written to `n` bytes from index
/// `offset` on.
proof fn encode_step(
    before: Seq<u8>,
    after: Seq<u8>,
    F: Seq<int>,
    d: nat,
    start: int,
    t: Seq<nat>,
    offset: int,
    n: int,
)
    requires
        0 < d,
        encode_progress(before, F, d, offset),
        0 <= start,
        start + t.len() <= 256,
        start * d == 8 * offset,
        0 <= n,
        t.len() * d == 8 * n,
        forall|k: int| 0 <= k < t.len() ==> #[trigger] t[k] == F[start + k],
        wordlist(d, t),
        after.len() == before.len(),
        offset + n <= after.len(),
        num_of_wordlist(d, t) == num_of_wordlist(8, bytelist(after.subrange(offset, offset + n))),
        forall|m: int| 0 <= m < offset ==> #[trigger] after[m] == before[m],
    ensures
        encode_progress(after, F, d, offset + n),
{
    let block = after.subrange(offset, offset + n);
    assert(0 <= offset) by (nonlinear_arith)
        requires
            start * d == 8 * offset,
            0 <= start,
    ;
    encode_block(F, d, start, t, offset, block);
    assert forall|m: int| 0 <= m < offset + n implies
        #[trigger] after[m] == ByteEncode_d(F, d)[m] by {
        if offset <= m {
            assert(block[m - offset] == ByteEncode_d(F, d)[offset + (m - offset)]);
        } else {
            assert(after[m] == before[m]);
        }
    }
}

/// The digits of a number, one by one
proof fn number_unfold(width: nat, l: Seq<nat>)
    ensures
        num_of_wordlist(width, l) == num_of_wordlist(width, l.skip(0)),
        forall|k: int| 0 <= k < l.len() ==> #[trigger] num_of_wordlist(width, l.skip(k))
            == l[k] + pow2(width) * num_of_wordlist(width, l.skip(k + 1)),
        num_of_wordlist(width, l.skip(l.len() as int)) == 0,
{
    assert(l.skip(0) =~= l);
    assert forall|k: int| 0 <= k < l.len() implies #[trigger] num_of_wordlist(width, l.skip(k))
        == l[k] + pow2(width) * num_of_wordlist(width, l.skip(k + 1)) by {
        assert(l.skip(k).drop_first() =~= l.skip(k + 1));
    }
}

spec fn words(t: Seq<u16>) -> Seq<nat> {
    t.map_values(|v: u16| v as nat)
}

proof fn encode_digits_d4(
    t0: u8, t1: u8, t2: u8, t3: u8, t4: u8, t5: u8, t6: u8, t7: u8,
    b0: u8, b1: u8, b2: u8, b3: u8,
)
    by (bit_vector)
    requires
        t0 < 16 && t1 < 16 && t2 < 16 && t3 < 16,
        t4 < 16 && t5 < 16 && t6 < 16 && t7 < 16,
        b0 == t0 | (t1 << 4),
        b1 == t2 | (t3 << 4),
        b2 == t4 | (t5 << 4),
        b3 == t6 | (t7 << 4),
    ensures
        t0 + 16 * (t1 + 16 * (t2 + 16 * (t3 + 16 * (t4 + 16 * (t5 + 16 * (t6 + 16 * t7))))))
            == b0 + 256 * (b1 + 256 * (b2 + 256 * b3)),
{
}

pub(crate) proof fn compress_d4_block(
    before: Seq<u8>,
    after: Seq<u8>,
    p: Poly,
    i: int,
    t: Seq<u8>,
)
    requires
        0 <= i < 32,
        compress_progress(before, p, 4, 4 * i),
        t.len() == 8,
        forall|k: int| 0 <= k < 8 ==> #[trigger] t[k] < 16
            && t[k] as int == Compress_d(zq(p.coeffs@[8 * i + k] as int), 4),
        after == before
            .update(4 * i, t[0] | (t[1] << 4))
            .update(4 * i + 1, t[2] | (t[3] << 4))
            .update(4 * i + 2, t[4] | (t[5] << 4))
            .update(4 * i + 3, t[6] | (t[7] << 4)),
    ensures
        compress_progress(after, p, 4, 4 * (i + 1)),
{
    let b = after.subrange(4 * i, 4 * i + 4);
    encode_digits_d4(t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], b[0], b[1], b[2], b[3]);
    pow2_values();
    number_unfold(4, bytelist(t));
    number_unfold(8, bytelist(b));
    let F = compress_polynomial(poly_view(p), 4);
    encode_step(before, after, F, 4, 8 * i, bytelist(t), 4 * i, 4);
}

proof fn encode_digits_d5(
    t0: u8, t1: u8, t2: u8, t3: u8, t4: u8, t5: u8, t6: u8, t7: u8,
    b0: u8, b1: u8, b2: u8, b3: u8, b4: u8,
)
    by (bit_vector)
    requires
        t0 < 32 && t1 < 32 && t2 < 32 && t3 < 32,
        t4 < 32 && t5 < 32 && t6 < 32 && t7 < 32,
        b0 == t0 | (t1 << 5),
        b1 == (t1 >> 3) | (t2 << 2) | (t3 << 7),
        b2 == (t3 >> 1) | (t4 << 4),
        b3 == (t4 >> 4) | (t5 << 1) | (t6 << 6),
        b4 == (t6 >> 2) | (t7 << 3),
    ensures
        t0 + 32 * (t1 + 32 * (t2 + 32 * (t3 + 32 * (t4 + 32 * (t5 + 32 * (t6 + 32 * t7))))))
            == b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * b4))),
{
}

pub(crate) proof fn compress_d5_block(
    before: Seq<u8>,
    after: Seq<u8>,
    p: Poly,
    i: int,
    t: Seq<u8>,
)
    requires
        0 <= i < 32,
        compress_progress(before, p, 5, 5 * i),
        t.len() == 8,
        forall|k: int| 0 <= k < 8 ==> #[trigger] t[k] < 32
            && t[k] as int == Compress_d(zq(p.coeffs@[8 * i + k] as int), 5),
        after == before
            .update(5 * i, t[0] | (t[1] << 5))
            .update(5 * i + 1, (t[1] >> 3) | (t[2] << 2) | (t[3] << 7))
            .update(5 * i + 2, (t[3] >> 1) | (t[4] << 4))
            .update(5 * i + 3, (t[4] >> 4) | (t[5] << 1) | (t[6] << 6))
            .update(5 * i + 4, (t[6] >> 2) | (t[7] << 3)),
    ensures
        compress_progress(after, p, 5, 5 * (i + 1)),
{
    let b = after.subrange(5 * i, 5 * i + 5);
    encode_digits_d5(
        t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], b[0], b[1], b[2], b[3], b[4],
    );
    pow2_values();
    number_unfold(5, bytelist(t));
    number_unfold(8, bytelist(b));
    let F = compress_polynomial(poly_view(p), 5);
    encode_step(before, after, F, 5, 8 * i, bytelist(t), 5 * i, 5);
}

proof fn encode_digits_d10(
    t0: u16, t1: u16, t2: u16, t3: u16,
    b0: u8, b1: u8, b2: u8, b3: u8, b4: u8,
)
    by (bit_vector)
    requires
        t0 < 1024 && t1 < 1024 && t2 < 1024 && t3 < 1024,
        b0 == (t0 & 0xFF) as u8,
        b1 == ((t0 >> 8) | ((t1 << 2) & 0xFF)) as u8,
        b2 == ((t1 >> 6) | ((t2 << 4) & 0xFF)) as u8,
        b3 == ((t2 >> 4) | ((t3 << 6) & 0xFF)) as u8,
        b4 == (t3 >> 2) as u8,
    ensures
        t0 + 1024 * (t1 + 1024 * (t2 + 1024 * t3))
            == b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * b4))),
{
}

pub(crate) proof fn compress_d10_block(
    before: Seq<u8>,
    after: Seq<u8>,
    p: Poly,
    j: int,
    t: Seq<u16>,
)
    requires
        0 <= j < 64,
        compress_progress(before, p, 10, 5 * j),
        t.len() == 4,
        forall|k: int| 0 <= k < 4 ==> #[trigger] t[k] < 1024
            && t[k] as int == Compress_d(zq(p.coeffs@[4 * j + k] as int), 10),
        after == before
            .update(5 * j, (t[0] & 0xFF) as u8)
            .update(5 * j + 1, ((t[0] >> 8) | ((t[1] << 2) & 0xFF)) as u8)
            .update(5 * j + 2, ((t[1] >> 6) | ((t[2] << 4) & 0xFF)) as u8)
            .update(5 * j + 3, ((t[2] >> 4) | ((t[3] << 6) & 0xFF)) as u8)
            .update(5 * j + 4, (t[3] >> 2) as u8),
    ensures
        compress_progress(after, p, 10, 5 * (j + 1)),
{
    let b = after.subrange(5 * j, 5 * j + 5);
    encode_digits_d10(t[0], t[1], t[2], t[3], b[0], b[1], b[2], b[3], b[4]);
    pow2_values();
    number_unfold(10, words(t));
    number_unfold(8, bytelist(b));
    let F = compress_polynomial(poly_view(p), 10);
    encode_step(before, after, F, 10, 4 * j, words(t), 5 * j, 5);
}

proof fn encode_digits_d11(
    t0: u16, t1: u16, t2: u16, t3: u16, t4: u16, t5: u16, t6: u16, t7: u16,
    b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8, b8: u8, b9: u8, b10: u8,
)
    by (bit_vector)
    requires
        t0 < 2048 && t1 < 2048 && t2 < 2048 && t3 < 2048,
        t4 < 2048 && t5 < 2048 && t6 < 2048 && t7 < 2048,
        b0 == (t0 & 0xFF) as u8,
        b1 == ((t0 >> 8) | ((t1 << 3) & 0xFF)) as u8,
        b2 == ((t1 >> 5) | ((t2 << 6) & 0xFF)) as u8,
        b3 == ((t2 >> 2) & 0xFF) as u8,
        b4 == ((t2 >> 10) | ((t3 << 1) & 0xFF)) as u8,
        b5 == ((t3 >> 7) | ((t4 << 4) & 0xFF)) as u8,
        b6 == ((t4 >> 4) | ((t5 << 7) & 0xFF)) as u8,
        b7 == ((t5 >> 1) & 0xFF) as u8,
        b8 == ((t5 >> 9) | ((t6 << 2) & 0xFF)) as u8,
        b9 == ((t6 >> 6) | ((t7 << 5) & 0xFF)) as u8,
        b10 == (t7 >> 3) as u8,
    ensures
        t0 + 2048 * (t1 + 2048 * (t2 + 2048 * (t3 + 2048 * (t4 + 2048 * (t5 + 2048 * (t6 + 2048
            * t7))))))
            == b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 *
                (b7 + 256 * (b8 + 256 * (b9 + 256 * b10))))))))),
{
}

pub(crate) proof fn compress_d11_block(
    before: Seq<u8>,
    after: Seq<u8>,
    p: Poly,
    j: int,
    t: Seq<u16>,
)
    requires
        0 <= j < 32,
        compress_progress(before, p, 11, 11 * j),
        t.len() == 8,
        forall|k: int| 0 <= k < 8 ==> #[trigger] t[k] < 2048
            && t[k] as int == Compress_d(zq(p.coeffs@[8 * j + k] as int), 11),
        after == before
            .update(11 * j, (t[0] & 0xFF) as u8)
            .update(11 * j + 1, ((t[0] >> 8) | ((t[1] << 3) & 0xFF)) as u8)
            .update(11 * j + 2, ((t[1] >> 5) | ((t[2] << 6) & 0xFF)) as u8)
            .update(11 * j + 3, ((t[2] >> 2) & 0xFF) as u8)
            .update(11 * j + 4, ((t[2] >> 10) | ((t[3] << 1) & 0xFF)) as u8)
            .update(11 * j + 5, ((t[3] >> 7) | ((t[4] << 4) & 0xFF)) as u8)
            .update(11 * j + 6, ((t[4] >> 4) | ((t[5] << 7) & 0xFF)) as u8)
            .update(11 * j + 7, ((t[5] >> 1) & 0xFF) as u8)
            .update(11 * j + 8, ((t[5] >> 9) | ((t[6] << 2) & 0xFF)) as u8)
            .update(11 * j + 9, ((t[6] >> 6) | ((t[7] << 5) & 0xFF)) as u8)
            .update(11 * j + 10, (t[7] >> 3) as u8),
    ensures
        compress_progress(after, p, 11, 11 * (j + 1)),
{
    let b = after.subrange(11 * j, 11 * j + 11);
    encode_digits_d11(
        t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], b[0], b[1], b[2], b[3], b[4], b[5], b[6],
        b[7], b[8], b[9], b[10],
    );
    pow2_values();
    number_unfold(11, words(t));
    number_unfold(8, bytelist(b));
    let F = compress_polynomial(poly_view(p), 11);
    encode_step(before, after, F, 11, 8 * j, words(t), 11 * j, 11);
}

proof fn encode_digits_d12(t0: u16, t1: u16, b0: u8, b1: u8, b2: u8)
    by (bit_vector)
    requires
        t0 < 4096 && t1 < 4096,
        b0 == (t0 & 0xFF) as u8,
        b1 == ((t0 >> 8) | ((t1 << 4) & 0xF0)) as u8,
        b2 == (t1 >> 4) as u8,
    ensures
        t0 + 4096 * t1
            == b0 + 256 * (b1 + 256 * b2),
{
}

pub(crate) proof fn tobytes_block(
    before: Seq<u8>,
    after: Seq<u8>,
    p: Poly,
    i: int,
    t0: u16,
    t1: u16,
)
    requires
        poly_bound(p, 0, 3329),
        0 <= i < 128,
        encode_progress(before, residues(poly_view(p)), 12, 3 * i),
        t0 as int == p.coeffs@[2 * i],
        t1 as int == p.coeffs@[2 * i + 1],
        after == before
            .update(3 * i, (t0 & 0xFF) as u8)
            .update(3 * i + 1, ((t0 >> 8) | ((t1 << 4) & 0xF0)) as u8)
            .update(3 * i + 2, (t1 >> 4) as u8),
    ensures
        encode_progress(after, residues(poly_view(p)), 12, 3 * (i + 1)),
{
    let t = seq![t0 as nat, t1 as nat];
    let b = after.subrange(3 * i, 3 * i + 3);
    encode_digits_d12(t0, t1, b[0], b[1], b[2]);
    pow2_values();
    number_unfold(12, t);
    number_unfold(8, bytelist(b));
    encode_step(before, after, residues(poly_view(p)), 12, 2 * i, t, 3 * i, 3);
}

// Compression to one bit

/// The lowest `count` bits of byte `i` of the message are set, the others are 0.
pub(crate) open spec fn message_byte(p: Poly, i: int, byte: u8, count: int) -> bool {
    forall|k: u8| k < 8 ==> #[trigger] ((byte >> k) & 1) == if k < count {
        Compress_d(zq(p.coeffs@[8 * i + k] as int), 1)
    } else {
        0
    }
}

pub(crate) proof fn message_byte_init(p: Poly, i: int)
    ensures
        message_byte(p, i, 0, 0),
{
    assert(forall|k: u8| k < 8 ==> #[trigger] ((0u8 >> k) & 1) == 0) by (bit_vector);
}

pub(crate) proof fn message_byte_step(p: Poly, i: int, j: usize, byte: u8, t: u8)
    requires
        j < 8,
        message_byte(p, i, byte, j as int),
        t < 2,
        t as int == Compress_d(zq(p.coeffs@[8 * i + j] as int), 1),
    ensures
        message_byte(p, i, byte | (t << j), j + 1),
{
    let n = j as u8;
    let next = byte | (t << j);
    assert((byte >> n) & 1 == 0);
    assert forall|k: u8| k < 8 implies #[trigger] ((next >> k) & 1) == if k == n {
        t
    } else {
        (byte >> k) & 1
    } by {
        assert(((byte | (t << j)) >> k) & 1 == if k == n { t } else { (byte >> k) & 1 })
            by (bit_vector)
            requires
                k < 8,
                j < 8,
                n == j as u8,
                t < 2,
                (byte >> n) & 1 == 0,
        ;
    }
}

pub(crate) proof fn compress_d1_block(before: Seq<u8>, after: Seq<u8>, p: Poly, i: int)
    requires
        0 <= i < 32,
        compress_progress(before, p, 1, i),
        after == before.update(i, after[i]),
        message_byte(p, i, after[i], 8),
    ensures
        compress_progress(after, p, 1, i + 1),
{
    let F = compress_polynomial(poly_view(p), 1);
    pow2_values();
    assert forall|j: int| 0 <= j < 8 implies #[trigger] int_bit(after[i] as int, j as nat)
        == int_bit(F[(8 * i + j) / 1], ((8 * i + j) % 1) as nat) by {
        byte_bit(after[i], j as u8);
        assert(F[8 * i + j] == Compress_d(zq(p.coeffs@[8 * i + j as u8] as int), 1));
    }
    encode_byte(F, 1, i, after[i]);
}

// =============================================================================
// Loops that decode
// =============================================================================

/// `t` are the integers that ByteDecode_d returns from index `start` on.
pub(crate) open spec fn decoded_block<T: Integer>(
    input: Seq<u8>,
    d: nat,
    start: int,
    t: Seq<T>,
) -> bool {
    forall|k: int| 0 <= k < t.len() ==> #[trigger] t[k] as int == decoded_int(input, d, start + k)
        && (t[k] as int) < pow2(d)
}

/// The first `count` coefficients are decoded and decompressed.
pub(crate) open spec fn decompress_progress(
    output: Seq<i16>,
    input: Seq<u8>,
    d: nat,
    count: int,
) -> bool {
    forall|i: int| 0 <= i < count ==> 0 <= #[trigger] output[i] < 3329
        && zq(output[i] as int) == Decompress_d(decoded_int(input, d, i), d)
}

pub(crate) proof fn decompress_refines(p: Poly, input: Seq<u8>, d: nat)
    requires
        input.len() == 32 * d,
        0 < d < 12,
        decompress_progress(p.coeffs@, input, d, 256),
    ensures
        poly_view(p) == decompress_polynomial(ByteDecode_d(input, d), d),
        poly_bound(p, 0, 3329),
{
    let expected = decompress_polynomial(ByteDecode_d(input, d), d);
    assert forall|i: int| 0 <= i < 256 implies
        #[trigger] poly_view(p).coefficients[i] == expected.coefficients[i] by {
        decode_is_exact(input, d, i);
    }
    assert(poly_view(p).coefficients =~= expected.coefficients);
}

proof fn decode_digits_d4(t0: u8, t1: u8, b0: u8)
    by (bit_vector)
    requires
        t0 == b0 & 0xF,
        t1 == (b0 >> 4) & 0xF,
    ensures
        t0 < 16 && t1 < 16,
        t0 + 16 * t1
            == b0,
{
}

pub(crate) proof fn decompress_d4_block(input: Seq<u8>, i: int, t: Seq<u8>)
    requires
        input.len() == 128,
        0 <= i < 128,
        t.len() == 2,
        t[0] == input[i] & 0xF,
        t[1] == (input[i] >> 4) & 0xF,
    ensures
        decoded_block(input, 4, 2 * i, t),
        t[0] < 16,
        t[1] < 16,
{
    let a = input.subrange(i, i + 1);
    decode_digits_d4(t[0], t[1], input[i]);
    pow2_values();
    number_unfold(4, bytelist(t));
    number_unfold(8, bytelist(a));
    decode_block(input, 4, 2 * i, bytelist(t), i);
    assert forall|k: int| 0 <= k < 2 implies
        #[trigger] t[k] as int == decoded_int(input, 4, 2 * i + k)
        && t[k] < pow2(4) by {
        assert(bytelist(t)[k] == t[k]);
    }
}

proof fn decode_digits_d5(
    t0: u8, t1: u8, t2: u8, t3: u8, t4: u8, t5: u8, t6: u8, t7: u8,
    b0: u8, b1: u8, b2: u8, b3: u8, b4: u8,
)
    by (bit_vector)
    requires
        t0 == 0x1F & b0,
        t1 == 0x1F & ((b0 >> 5) | (b1 << 3)),
        t2 == 0x1F & (b1 >> 2),
        t3 == 0x1F & ((b1 >> 7) | (b2 << 1)),
        t4 == 0x1F & ((b2 >> 4) | (b3 << 4)),
        t5 == 0x1F & (b3 >> 1),
        t6 == 0x1F & ((b3 >> 6) | (b4 << 2)),
        t7 == 0x1F & (b4 >> 3),
    ensures
        t0 < 32 && t1 < 32 && t2 < 32 && t3 < 32,
        t4 < 32 && t5 < 32 && t6 < 32 && t7 < 32,
        t0 + 32 * (t1 + 32 * (t2 + 32 * (t3 + 32 * (t4 + 32 * (t5 + 32 * (t6 + 32 * t7))))))
            == b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * b4))),
{
}

pub(crate) proof fn decompress_d5_block(input: Seq<u8>, i: int, t: Seq<u8>)
    requires
        input.len() == 160,
        0 <= i < 32,
        t.len() == 8,
        ({
            let a = input.subrange(5 * i, 5 * i + 5);
            &&& t[0] == 0x1F & a[0]
            &&& t[1] == 0x1F & ((a[0] >> 5) | (a[1] << 3))
            &&& t[2] == 0x1F & (a[1] >> 2)
            &&& t[3] == 0x1F & ((a[1] >> 7) | (a[2] << 1))
            &&& t[4] == 0x1F & ((a[2] >> 4) | (a[3] << 4))
            &&& t[5] == 0x1F & (a[3] >> 1)
            &&& t[6] == 0x1F & ((a[3] >> 6) | (a[4] << 2))
            &&& t[7] == 0x1F & (a[4] >> 3)
        }),
    ensures
        decoded_block(input, 5, 8 * i, t),
{
    let a = input.subrange(5 * i, 5 * i + 5);
    decode_digits_d5(
        t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], a[0], a[1], a[2], a[3], a[4],
    );
    pow2_values();
    number_unfold(5, bytelist(t));
    number_unfold(8, bytelist(a));
    decode_block(input, 5, 8 * i, bytelist(t), 5 * i);
    assert forall|k: int| 0 <= k < 8 implies
        #[trigger] t[k] as int == decoded_int(input, 5, 8 * i + k)
        && t[k] < pow2(5) by {
        assert(bytelist(t)[k] == t[k]);
    }
}

proof fn decode_digits_d10(
    t0: u16, t1: u16, t2: u16, t3: u16,
    b0: u8, b1: u8, b2: u8, b3: u8, b4: u8,
)
    by (bit_vector)
    requires
        t0 == 0x3FF & (b0 as u16 | ((b1 as u16) << 8)),
        t1 == 0x3FF & ((b1 as u16 >> 2) | ((b2 as u16) << 6)),
        t2 == 0x3FF & ((b2 as u16 >> 4) | ((b3 as u16) << 4)),
        t3 == 0x3FF & ((b3 as u16 >> 6) | ((b4 as u16) << 2)),
    ensures
        t0 < 1024 && t1 < 1024 && t2 < 1024 && t3 < 1024,
        t0 + 1024 * (t1 + 1024 * (t2 + 1024 * t3))
            == b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * b4))),
{
}

pub(crate) proof fn decompress_d10_block(input: Seq<u8>, j: int, t: Seq<u16>)
    requires
        input.len() == 320,
        0 <= j < 64,
        t.len() == 4,
        ({
            let a = input.subrange(5 * j, 5 * j + 5);
            &&& t[0] == 0x3FF & (a[0] as u16 | ((a[1] as u16) << 8))
            &&& t[1] == 0x3FF & ((a[1] as u16 >> 2) | ((a[2] as u16) << 6))
            &&& t[2] == 0x3FF & ((a[2] as u16 >> 4) | ((a[3] as u16) << 4))
            &&& t[3] == 0x3FF & ((a[3] as u16 >> 6) | ((a[4] as u16) << 2))
        }),
    ensures
        decoded_block(input, 10, 4 * j, t),
{
    let a = input.subrange(5 * j, 5 * j + 5);
    decode_digits_d10(t[0], t[1], t[2], t[3], a[0], a[1], a[2], a[3], a[4]);
    pow2_values();
    number_unfold(10, words(t));
    number_unfold(8, bytelist(a));
    decode_block(input, 10, 4 * j, words(t), 5 * j);
    assert forall|k: int| 0 <= k < 4 implies
        #[trigger] t[k] as int == decoded_int(input, 10, 4 * j + k)
        && t[k] < pow2(10) by {
        assert(words(t)[k] == t[k]);
    }
}

proof fn decode_digits_d11(
    t0: u16, t1: u16, t2: u16, t3: u16, t4: u16, t5: u16, t6: u16, t7: u16,
    b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8, b8: u8, b9: u8, b10: u8,
)
    by (bit_vector)
    requires
        t0 == 0x7FF & (b0 as u16 | ((b1 as u16) << 8)),
        t1 == 0x7FF & ((b1 as u16 >> 3) | ((b2 as u16) << 5)),
        t2 == 0x7FF & ((b2 as u16 >> 6) | ((b3 as u16) << 2) | ((b4 as u16) << 10)),
        t3 == 0x7FF & ((b4 as u16 >> 1) | ((b5 as u16) << 7)),
        t4 == 0x7FF & ((b5 as u16 >> 4) | ((b6 as u16) << 4)),
        t5 == 0x7FF & ((b6 as u16 >> 7) | ((b7 as u16) << 1) | ((b8 as u16) << 9)),
        t6 == 0x7FF & ((b8 as u16 >> 2) | ((b9 as u16) << 6)),
        t7 == 0x7FF & ((b9 as u16 >> 5) | ((b10 as u16) << 3)),
    ensures
        t0 < 2048 && t1 < 2048 && t2 < 2048 && t3 < 2048,
        t4 < 2048 && t5 < 2048 && t6 < 2048 && t7 < 2048,
        t0 + 2048 * (t1 + 2048 * (t2 + 2048 * (t3 + 2048 * (t4 + 2048 * (t5 + 2048 * (t6 + 2048
            * t7))))))
            == b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 *
                (b7 + 256 * (b8 + 256 * (b9 + 256 * b10))))))))),
{
}

pub(crate) proof fn decompress_d11_block(input: Seq<u8>, j: int, t: Seq<u16>)
    requires
        input.len() == 352,
        0 <= j < 32,
        t.len() == 8,
        ({
            let a = input.subrange(11 * j, 11 * j + 11);
            &&& t[0] == 0x7FF & (a[0] as u16 | ((a[1] as u16) << 8))
            &&& t[1] == 0x7FF & ((a[1] as u16 >> 3) | ((a[2] as u16) << 5))
            &&& t[2] == 0x7FF & ((a[2] as u16 >> 6) | ((a[3] as u16) << 2) | ((a[4] as u16) << 10))
            &&& t[3] == 0x7FF & ((a[4] as u16 >> 1) | ((a[5] as u16) << 7))
            &&& t[4] == 0x7FF & ((a[5] as u16 >> 4) | ((a[6] as u16) << 4))
            &&& t[5] == 0x7FF & ((a[6] as u16 >> 7) | ((a[7] as u16) << 1) | ((a[8] as u16) << 9))
            &&& t[6] == 0x7FF & ((a[8] as u16 >> 2) | ((a[9] as u16) << 6))
            &&& t[7] == 0x7FF & ((a[9] as u16 >> 5) | ((a[10] as u16) << 3))
        }),
    ensures
        decoded_block(input, 11, 8 * j, t),
{
    let a = input.subrange(11 * j, 11 * j + 11);
    decode_digits_d11(
        t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], a[0], a[1], a[2], a[3], a[4], a[5], a[6],
        a[7], a[8], a[9], a[10],
    );
    pow2_values();
    number_unfold(11, words(t));
    number_unfold(8, bytelist(a));
    decode_block(input, 11, 8 * j, words(t), 11 * j);
    assert forall|k: int| 0 <= k < 8 implies
        #[trigger] t[k] as int == decoded_int(input, 11, 8 * j + k)
        && t[k] < pow2(11) by {
        assert(words(t)[k] == t[k]);
    }
}

/// The selection between 0 and 1665 by a message bit is its decompression.
pub(crate) proof fn decompress_d1_message_bit(msg: Seq<u8>, i: int, j: usize)
    requires
        msg.len() == 32,
        0 <= i < 32,
        j < 8,
    ensures
        Decompress_d(decoded_int(msg, 1, 8 * i + j), 1)
            == zq(if (msg[i] & (1u8 << j)) as u16 != 0 { 1665int } else { 0int }),
{
    let x = msg[i];
    let b = BytesToBits(msg).subrange((8 * i + j) * 1, (8 * i + j) * 1 + 1);
    pow2_values();
    byte_bit(x, j as u8);
    assert(((x & (1u8 << j)) as u16 != 0) == ((x >> (j as u8)) & 1 == 1)
        && ((x >> (j as u8)) & 1 == 0 || (x >> (j as u8)) & 1 == 1)) by (bit_vector)
        requires
            j < 8,
    ;
    assert(bits_to_int(b.drop_first()) == 0);
    assert(decoded_int(msg, 1, 8 * i + j) == int_bit(x as int, j as nat));
}

proof fn decode_digits_d12(t0: i16, t1: i16, b0: u8, b1: u8, b2: u8)
    by (bit_vector)
    requires
        t0 == b0 as i16 | (((b1 as i16) << 8) & 0xFFF),
        t1 == (b1 as i16 >> 4) | ((b2 as i16) << 4),
    ensures
        0 <= t0 < 4096,
        0 <= t1 < 4096,
        t0 + 4096 * t1
            == b0 + 256 * (b1 + 256 * b2),
{
}

pub(crate) proof fn frombytes_block(input: Seq<u8>, i: int, t0: i16, t1: i16, t2: i16)
    requires
        input.len() == 384,
        0 <= i < 128,
        t0 == input[3 * i],
        t1 == input[3 * i + 1],
        t2 == input[3 * i + 2],
    ensures
        (t0 | ((t1 << 8) & 0xFFF)) as int == decoded_int(input, 12, 2 * i),
        ((t1 >> 4) | (t2 << 4)) as int == decoded_int(input, 12, 2 * i + 1),
{
    let a = input.subrange(3 * i, 3 * i + 3);
    let (r0, r1) = (t0 | ((t1 << 8) & 0xFFF), (t1 >> 4) | (t2 << 4));
    decode_digits_d12(r0, r1, a[0], a[1], a[2]);
    let t = seq![r0 as nat, r1 as nat];
    pow2_values();
    number_unfold(12, t);
    number_unfold(8, bytelist(a));
    decode_block(input, 12, 2 * i, t, 3 * i);
    assert(t[0] == decoded_int(input, 12, 2 * i + 0));
}

/// The coefficients are not reduced modulo q, but represent the same integers
/// modulo q.
pub(crate) proof fn frombytes_refines(p: Poly, input: Seq<u8>)
    requires
        input.len() == 384,
        forall|k: int| 0 <= k < 256 ==>
            #[trigger] p.coeffs@[k] as int == decoded_int(input, 12, k),
    ensures
        poly_view(p) == polynomial_from_ints(ByteDecode_d(input, 12)),
        poly_bound(p, 0, 4096),
{
    let expected = polynomial_from_ints(ByteDecode_d(input, 12));
    pow2_values();
    assert forall|k: int| 0 <= k < 256 implies 0 <= #[trigger] p.coeffs@[k] < 4096
        && poly_view(p).coefficients[k] == expected.coefficients[k] by {
        decode_is_exact(input, 12, k);
    }
    assert(poly_view(p).coefficients =~= expected.coefficients);
}

} // verus!
