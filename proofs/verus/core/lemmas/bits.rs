// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Integers and their bits. The `width`-bit words of a list, and hence the number
// of the list as in HOL Light, have the same bits.

use crate::assumptions::hol_light::{bytelist, num_of_wordlist, wordlist};
use crate::specs::algebra::pow2;
use crate::specs::fips203::encoding::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

pub(crate) proof fn pow2_values()
    ensures
        pow2(0) == 1,
        pow2(1) == 2,
        pow2(2) == 4,
        pow2(3) == 8,
        pow2(4) == 16,
        pow2(5) == 32,
        pow2(6) == 64,
        pow2(7) == 128,
        pow2(8) == 256,
        pow2(9) == 512,
        pow2(10) == 1024,
        pow2(11) == 2048,
        pow2(12) == 4096,
{
    reveal_with_fuel(pow2, 13);
}

pub(crate) proof fn pow2_pos(n: nat)
    ensures
        0 < pow2(n),
    decreases n,
{
    if n > 0 {
        pow2_pos((n - 1) as nat);
    }
}

pub(crate) proof fn pow2_add(m: nat, n: nat)
    ensures
        pow2(m + n) == pow2(m) * pow2(n),
    decreases m,
{
    if m == 0 {
        assert(pow2(0) == 1);
    } else {
        pow2_add((m - 1) as nat, n);
        assert(pow2(m + n) == 2 * pow2((m - 1) as nat + n));
        assert(pow2(m) * pow2(n) == 2 * (pow2((m - 1) as nat) * pow2(n))) by (nonlinear_arith)
            requires
                pow2(m) == 2 * pow2((m - 1) as nat),
        ;
    }
}

// =============================================================================
// An integer is determined by its bits
// =============================================================================

proof fn int_bit_half(a: int, j: nat)
    requires
        0 <= a,
    ensures
        int_bit(a, 0) == a % 2,
        int_bit(a, j + 1) == int_bit(a / 2, j),
{
    pow2_pos(j);
    assert(pow2(0) == 1);
    lemma_div_denominator(a, 2, pow2(j) as int);
}

/// The lowest `n` bits of `a`
pub(crate) open spec fn low_bits(a: int, n: nat) -> Seq<int> {
    Seq::new(n, |j: int| int_bit(a, j as nat))
}

pub(crate) proof fn bits_of_int(a: int, n: nat)
    requires
        0 <= a < pow2(n),
    ensures
        bits_to_int(low_bits(a, n)) == a,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        bits_of_int(a / 2, m);
        int_bit_half(a, 0);
        assert forall|j: int| 0 <= j < m implies
            low_bits(a, n).drop_first()[j] == #[trigger] low_bits(a / 2, m)[j] by {
            int_bit_half(a, j as nat);
        }
        assert(low_bits(a, n).drop_first() =~= low_bits(a / 2, m));
    }
}

pub(crate) proof fn same_bits(a: int, b: int, n: nat)
    requires
        0 <= a < pow2(n),
        0 <= b < pow2(n),
        forall|j: nat| j < n ==> #[trigger] int_bit(a, j) == int_bit(b, j),
    ensures
        a == b,
{
    bits_of_int(a, n);
    bits_of_int(b, n);
    assert(low_bits(a, n) =~= low_bits(b, n));
}

pub(crate) proof fn bits_to_int_bits(b: Seq<int>)
    requires
        forall|j: int| 0 <= j < b.len() ==> 0 <= #[trigger] b[j] <= 1,
    ensures
        0 <= bits_to_int(b) < pow2(b.len()),
        forall|j: nat| j < b.len() ==> #[trigger] int_bit(bits_to_int(b), j) == b[j as int],
    decreases b.len(),
{
    if b.len() > 0 {
        let rest = b.drop_first();
        assert forall|j: int| 0 <= j < rest.len() implies 0 <= #[trigger] rest[j] <= 1 by {
            assert(rest[j] == b[j + 1]);
        }
        bits_to_int_bits(rest);
        let a = bits_to_int(b);
        assert(a / 2 == bits_to_int(rest) && a % 2 == b[0]);
        assert forall|j: nat| j < b.len() implies #[trigger] int_bit(a, j) == b[j as int] by {
            if j == 0 {
                int_bit_half(a, 0);
            } else {
                int_bit_half(a, (j - 1) as nat);
                assert(rest[j - 1] == b[j as int]);
            }
        }
    }
}

/// Bit `j` of a byte in machine arithmetic
pub(crate) proof fn byte_bit(x: u8, j: u8)
    requires
        j < 8,
    ensures
        int_bit(x as int, j as nat) == (x >> j) & 1,
{
    pow2_values();
    assert(j == 0 || j == 1 || j == 2 || j == 3 || j == 4 || j == 5 || j == 6 || j == 7);
    assert((x >> 0) & 1 == x as int / 1 % 2 && (x >> 1) & 1 == x as int / 2 % 2
        && (x >> 2) & 1 == x as int / 4 % 2 && (x >> 3) & 1 == x as int / 8 % 2
        && (x >> 4) & 1 == x as int / 16 % 2 && (x >> 5) & 1 == x as int / 32 % 2
        && (x >> 6) & 1 == x as int / 64 % 2 && (x >> 7) & 1 == x as int / 128 % 2)
        by (bit_vector);
}

// =============================================================================
// Lists of words
// =============================================================================

/// The bits of `low`, followed by those of `high`
proof fn int_bit_concat(low: int, high: int, width: nat, k: nat)
    requires
        0 <= low < pow2(width),
        0 <= high,
    ensures
        int_bit(low + pow2(width) * high, k) == if k < width {
            int_bit(low, k)
        } else {
            int_bit(high, (k - width) as nat)
        },
    decreases width,
{
    if width > 0 {
        let less = (width - 1) as nat;
        let a = low + pow2(width) * high;
        pow2_pos(less);
        assert(pow2(width) * high == 2 * (pow2(less) * high)) by (nonlinear_arith)
            requires
                pow2(width) == 2 * pow2(less),
        ;
        assert(0 <= pow2(less) * high) by (nonlinear_arith)
            requires
                0 <= high,
        ;
        assert(a / 2 == low / 2 + pow2(less) * high && a % 2 == low % 2);
        if k == 0 {
            int_bit_half(a, 0);
            int_bit_half(low, 0);
        } else {
            int_bit_half(a, (k - 1) as nat);
            int_bit_half(low, (k - 1) as nat);
            int_bit_concat(low / 2, high, less, (k - 1) as nat);
        }
    } else {
        assert(pow2(0) * high == high) by (nonlinear_arith)
            requires
                pow2(0) == 1,
        ;
    }
}

pub(crate) proof fn wordlist_bit(width: nat, l: Seq<nat>, k: nat)
    requires
        0 < width,
        wordlist(width, l),
        k < l.len() * width,
    ensures
        0 <= k / width < l.len(),
        int_bit(num_of_wordlist(width, l) as int, k)
            == int_bit(l[k as int / width as int] as int, k % width),
    decreases l.len(),
{
    let rest = l.drop_first();
    if l.len() == 0 {
        assert(0 * width == 0) by (nonlinear_arith);
    } else {
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] < pow2(width) by {
            assert(rest[i] == l[i + 1]);
        }
        assert(l[0] < pow2(width));
        int_bit_concat(l[0] as int, num_of_wordlist(width, rest) as int, width, k);
        assert(l.len() * width == width + rest.len() * width) by (nonlinear_arith)
            requires
                l.len() == rest.len() + 1,
        ;
        if k < width {
            lemma_small_mod(k, width);
            lemma_basic_div(k as int, width as int);
        } else {
            wordlist_bit(width, rest, (k - width) as nat);
            lemma_div_minus_one(k as int, width as int);
            lemma_mod_sub_multiples_vanish(k as int, width as int);
        }
    }
}

pub(crate) proof fn wordlist_bound(width: nat, l: Seq<nat>)
    requires
        wordlist(width, l),
    ensures
        num_of_wordlist(width, l) < pow2(l.len() * width),
    decreases l.len(),
{
    if l.len() == 0 {
        pow2_pos(l.len() * width);
    } else {
        let rest = l.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] < pow2(width) by {
            assert(rest[i] == l[i + 1]);
        }
        wordlist_bound(width, rest);
        assert(l.len() * width == width + rest.len() * width) by (nonlinear_arith)
            requires
                l.len() == rest.len() + 1,
        ;
        pow2_add(width, rest.len() * width);
        assert(l[0] < pow2(width));
        assert(l[0] + pow2(width) * num_of_wordlist(width, rest)
            < pow2(width) * pow2(rest.len() * width)) by (nonlinear_arith)
            requires
                l[0] < pow2(width),
                num_of_wordlist(width, rest) + 1 <= pow2(rest.len() * width),
        ;
    }
}

pub(crate) proof fn bytelist_wordlist(x: Seq<u8>)
    ensures
        wordlist(8, bytelist(x)),
{
    pow2_values();
}

} // verus!
