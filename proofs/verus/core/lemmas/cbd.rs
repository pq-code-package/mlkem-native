// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Lemmas for the annotations of `poly_cbd2` and `poly_cbd3` in sampling.rs.
//
// The code loads 4 (or 3) bytes into a word `t` and adds its bits in groups of 2
// (or 3), all groups at once. The sums are the digits of a word `d`.

use crate::lemmas::bits::*;
use crate::lemmas::polynomial::*;
use crate::specs::fips203::encoding::*;
use crate::specs::fips203::sampling::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn load32_little_endian(x: Seq<u8>) -> u32 {
    x[0] as u32 | (x[1] as u32) << 8 | (x[2] as u32) << 16 | (x[3] as u32) << 24
}

pub(crate) open spec fn load24_little_endian(x: Seq<u8>) -> u32 {
    x[0] as u32 | (x[1] as u32) << 8 | (x[2] as u32) << 16
}

/// x - y in Line 5 of Algorithm 8
pub(crate) open spec fn cbd_coefficient(B: Seq<u8>, eta: nat, i: int) -> int {
    bit_sum(BytesToBits(B), 2 * i * eta, eta) - bit_sum(BytesToBits(B), 2 * i * eta + eta, eta)
}

/// The first `count` coefficients are done.
pub(crate) open spec fn cbd_progress(
    output: Seq<i16>,
    B: Seq<u8>,
    eta: nat,
    count: int,
) -> bool {
    forall|i: int| 0 <= i < count ==> {
        &&& #[trigger] output[i] == cbd_coefficient(B, eta, i)
        &&& -eta <= output[i] <= eta
    }
}

pub(crate) proof fn cbd_refines(output: Seq<i16>, B: Seq<u8>, eta: nat)
    requires
        output.len() == 256,
        cbd_progress(output, B, eta, 256),
    ensures
        polynomial_from_i16(output) == SamplePolyCBD_eta(B, eta),
        forall|i: int| 0 <= i < 256 ==> -(eta + 1) < #[trigger] output[i] < eta + 1,
{
    reveal(SamplePolyCBD_eta);
    assert(polynomial_from_i16(output).coefficients =~= SamplePolyCBD_eta(B, eta).coefficients);
}

// =============================================================================
// eta = 2
// =============================================================================

/// The sums in `d` don't overflow into each other.
pub(crate) proof fn cbd2_sums(t: u32)
    ensures
        (t & 0x55555555) + ((t >> 1) & 0x55555555) <= u32::MAX,
{
    assert(t & 0x55555555 <= 0x55555555 && (t >> 1) & 0x55555555 <= 0x55555555)
        by (bit_vector);
}

pub(crate) proof fn cbd2_digits(d: u32, j: u32)
    requires
        j < 8,
    ensures
        (d >> (4 * j)) & 3 <= 3,
        (d >> (4 * j + 2)) & 3 <= 3,
{
    assert(forall|x: u32| #[trigger] (x & 3) <= 3) by (bit_vector);
}

proof fn load32_bit(x: Seq<u8>, k: u32)
    requires
        k < 32,
    ensures
        (load32_little_endian(x) >> k) & 1 == int_bit(x[k as int / 8] as int, (k % 8) as nat),
{
    let (a, b, c, d) = (x[0], x[1], x[2], x[3]);
    let r = k % 8;
    let word = a as u32 | (b as u32) << 8 | (c as u32) << 16 | (d as u32) << 24;
    assert((word >> k) & 1 == if k < 8 {
        (a >> (r as u8)) & 1
    } else if k < 16 {
        (b >> (r as u8)) & 1
    } else if k < 24 {
        (c >> (r as u8)) & 1
    } else {
        (d >> (r as u8)) & 1
    }) by (bit_vector)
        requires
            word == a as u32 | (b as u32) << 8 | (c as u32) << 16 | (d as u32) << 24,
            k < 32,
            r == k % 8;
    byte_bit(x[k as int / 8], r as u8);
}

pub(crate) proof fn cbd2_step(
    before: Seq<i16>,
    after: Seq<i16>,
    B: Seq<u8>,
    i: int,
    j: u32,
    t: u32,
    d: u32,
    a: i16,
    b: i16,
)
    requires
        before.len() == 256,
        B.len() == 128,
        0 <= i < 32,
        j < 8,
        cbd_progress(before, B, 2, 8 * i + j),
        t == load32_little_endian(B.subrange(4 * i, 4 * i + 4)),
        d == (t & 0x55555555) + ((t >> 1) & 0x55555555),
        a == ((d >> (4 * j)) & 3) as i16,
        b == ((d >> (4 * j + 2)) & 3) as i16,
        after == before.update(8 * i + j, (a - b) as i16),
    ensures
        cbd_progress(after, B, 2, 8 * i + j + 1),
{
    let k = (4 * j) as u32;
    assert(a as int == ((t >> k) & 1) + ((t >> add(k, 1)) & 1)
        && b as int == ((t >> add(k, 2)) & 1) + ((t >> add(k, 3)) & 1)
        && 0 <= a <= 2 && 0 <= b <= 2) by (bit_vector)
        requires
            j < 8,
            k == 4 * j,
            a == ((d >> (4 * j)) & 3) as i16,
            b == ((d >> (4 * j + 2)) & 3) as i16,
            d == (t & 0x55555555) + ((t >> 1) & 0x55555555);
    let bits = BytesToBits(B);
    let start = 32 * i + k;
    assert forall|n: u32| n < 4 implies
        (t >> #[trigger] add(k, n)) & 1 == bits[start + n] by {
        load32_bit(B.subrange(4 * i, 4 * i + 4), add(k, n));
    }
    assert(add(k, 0) == k);
    reveal_with_fuel(bit_sum, 3);
    assert(cbd_coefficient(B, 2, 8 * i + j) == a - b);
}

// =============================================================================
// eta = 3
// =============================================================================

pub(crate) proof fn cbd3_sums(t: u32)
    ensures
        (t & 0x249249) + ((t >> 1) & 0x249249) + ((t >> 2) & 0x249249) <= u32::MAX,
{
    assert(t & 0x249249 <= 0x249249 && (t >> 1) & 0x249249 <= 0x249249
        && (t >> 2) & 0x249249 <= 0x249249) by (bit_vector);
}

pub(crate) proof fn cbd3_digits(d: u32, j: u32)
    requires
        j < 4,
    ensures
        (d >> (6 * j)) & 7 <= 7,
        (d >> (6 * j + 3)) & 7 <= 7,
{
    assert(forall|x: u32| #[trigger] (x & 7) <= 7) by (bit_vector);
}

proof fn load24_bit(x: Seq<u8>, k: u32)
    requires
        x.len() == 3,
        k < 24,
    ensures
        (load24_little_endian(x) >> k) & 1 == int_bit(x[k as int / 8] as int, (k % 8) as nat),
{
    load32_bit(x.push(0), k);
    let word = load24_little_endian(x);
    assert(word | 0u32 << 24 == word) by (bit_vector);
}

pub(crate) proof fn cbd3_step(
    before: Seq<i16>,
    after: Seq<i16>,
    B: Seq<u8>,
    i: int,
    j: u32,
    t: u32,
    d: u32,
    a: i16,
    b: i16,
)
    requires
        before.len() == 256,
        B.len() == 192,
        0 <= i < 64,
        j < 4,
        cbd_progress(before, B, 3, 4 * i + j),
        t == load24_little_endian(B.subrange(3 * i, 3 * i + 3)),
        d == (t & 0x249249) + ((t >> 1) & 0x249249) + ((t >> 2) & 0x249249),
        a == ((d >> (6 * j)) & 7) as i16,
        b == ((d >> (6 * j + 3)) & 7) as i16,
        after == before.update(4 * i + j, (a - b) as i16),
    ensures
        cbd_progress(after, B, 3, 4 * i + j + 1),
{
    let k = (6 * j) as u32;
    assert(a as int == ((t >> k) & 1) + ((t >> add(k, 1)) & 1) + ((t >> add(k, 2)) & 1)
        && b as int == ((t >> add(k, 3)) & 1) + ((t >> add(k, 4)) & 1) + ((t >> add(k, 5)) & 1)
        && 0 <= a <= 3 && 0 <= b <= 3) by (bit_vector)
        requires
            j < 4,
            k == 6 * j,
            a == ((d >> (6 * j)) & 7) as i16,
            b == ((d >> (6 * j + 3)) & 7) as i16,
            d == (t & 0x249249) + ((t >> 1) & 0x249249) + ((t >> 2) & 0x249249);
    let bits = BytesToBits(B);
    let start = 24 * i + k;
    assert forall|n: u32| n < 6 implies
        (t >> #[trigger] add(k, n)) & 1 == bits[start + n] by {
        load24_bit(B.subrange(3 * i, 3 * i + 3), add(k, n));
    }
    assert(add(k, 0) == k);
    reveal_with_fuel(bit_sum, 4);
    assert(cbd_coefficient(B, 3, 4 * i + j) == a - b);
}

} // verus!
