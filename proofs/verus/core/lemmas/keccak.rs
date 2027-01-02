// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Keccak-f[1600] in the HOL Light proofs is that of FIPS 202.

use crate::assumptions::hol_light_keccak as hol_light;
use crate::assumptions::hol_light_keccak::word_rol;
use crate::lemmas::sponge::*;
use crate::specs::fips202::keccak::*;
use vstd::prelude::*;
use vstd::wrapping::u64_specs;

verus! {

pub(crate) proof fn rotate_left_eq(x: u64, n: u32)
    requires
        0 < n < 64,
    ensures
        u64_specs::rotate_left(x, n) == keccak_rotate_left(x, n as i32),
{
    assert((x << n) | (x >> ((64 - n) as u32)) == (x << n) ^ (x >> ((64 - n) as u32)))
        by (bit_vector)
        requires
            0 < n < 64,
    ;
}

broadcast proof fn word_rol_eq(x: u64, n: u32)
    requires
        0 < n < 64,
    ensures
        #[trigger] word_rol(x, n) == keccak_rotate_left(x, n as i32),
{
    rotate_left_eq(x, n);
}

/// The two specifications bracket the column parities differently.
proof fn xor5_assoc(a: u64, b: u64, c: u64, d: u64, e: u64)
    ensures
        a ^ (b ^ (c ^ (d ^ e))) == a ^ b ^ c ^ d ^ e,
{
    assert(a ^ (b ^ (c ^ (d ^ e))) == a ^ b ^ c ^ d ^ e) by (bit_vector);
}

proof fn hol_light_round_eq(rc: u64, l: Seq<u64>)
    requires
        l.len() == 25,
    ensures
        hol_light::keccak_round(rc, l) == keccak_round(l, rc),
{
    hide(keccak_rotate_left);
    hide(word_rol);
    broadcast use word_rol_eq;

    xor5_assoc(l[0], l[5], l[10], l[15], l[20]);
    xor5_assoc(l[1], l[6], l[11], l[16], l[21]);
    xor5_assoc(l[2], l[7], l[12], l[17], l[22]);
    xor5_assoc(l[3], l[8], l[13], l[18], l[23]);
    xor5_assoc(l[4], l[9], l[14], l[19], l[24]);
    assert forall|x: u64| #[trigger] word_rol(x, 0) == x by {
        reveal(word_rol);
    }
    assert(hol_light::keccak_round(rc, l) =~= keccak_round(l, rc));
}

proof fn hol_light_rounds_eq(n: nat, l: Seq<u64>)
    requires
        l.len() == 25,
        n <= 24,
    ensures
        hol_light::keccak(n, l) == keccak_rounds(l, n),
    decreases n,
{
    hide(hol_light::keccak_round);
    hide(keccak_round);
    if n > 0 {
        let m = (n - 1) as nat;
        hol_light_rounds_eq(m, l);
        keccak_rounds_len(l, m);
        assert(hol_light::round_constants() =~= keccak_round_constants());
        hol_light_round_eq(keccak_round_constants()[n - 1], keccak_rounds(l, m));
    }
}

/// What the assembly computes is Keccak-f[1600].
pub(crate) broadcast proof fn hol_light_keccak_eq(l: Seq<u64>)
    requires
        l.len() == 25,
    ensures
        #[trigger] hol_light::keccak(24, l) == keccak_f1600(l),
{
    hol_light_rounds_eq(24, l);
}

} // verus!
