// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The definitions in which the HOL Light proofs state what the assembly
// computes. Most are in proofs/hol_light/common/mlkem_specs.ml; the comments
// name the file of the others.
//
// Names and formulas are those of HOL Light, so that they can be compared side
// by side. Correspondence: `x == y (mod &3329)` is `congruent(x, y)`, `rem` is
// `%`, `isum (0..n-1) f` is `isum(n, f)`, and `ival o x` is `ival(x)`. Lists of
// words are sequences of numbers.

use crate::specs::algebra::{pow2, reverse_bits};
use vstd::arithmetic::power::pow;
use vstd::prelude::*;

verus! {

pub open spec fn congruent(x: int, y: int) -> bool {
    (x - y) % 3329 == 0
}

pub open spec fn ival(x: Seq<i16>) -> spec_fn(nat) -> int {
    |i: nat| x[i as int] as int
}

pub open spec fn isum(count: nat, f: spec_fn(nat) -> int) -> int
    decreases count,
{
    if count == 0 {
        0
    } else {
        isum((count - 1) as nat, f) + f((count - 1) as nat)
    }
}

pub open spec fn bitreverse7(n: nat) -> nat {
    reverse_bits(n % 128, 7)
}

// Orders of coefficients

pub open spec fn avx2_ntt_order(i: nat) -> nat {
    bitreverse7(64 * (i / 64) + (i % 64) / 16 + 4 * (i % 16))
}

pub open spec fn avx2_ntt_order_prime(i: nat) -> nat {
    let j = bitreverse7(i);
    64 * (j / 64) + 16 * (j % 4) + (j % 64) / 4
}

// mlkem_nttunpack_avx2_asm.ml

pub open spec fn avx_order(i: nat) -> nat {
    let half = i / 128;
    let offset = i % 128;
    half * 128 + 16 * (offset % 8) + offset / 8
}

pub open spec fn avx_unorder(i: nat) -> nat {
    let half = i / 128;
    let offset = i % 128;
    half * 128 + 8 * (offset % 16) + offset / 16
}

// `permute_list l` and `unpermute_list l` at index `i` are `l[avx_order(i)]` and
// `l[avx_unorder(i)]`.

// Functions

pub open spec fn tomont_3329(a: spec_fn(nat) -> int) -> spec_fn(nat) -> int {
    |i: nat| (pow(2, 16) * a(i)) % 3329
}

pub open spec fn forward_ntt(f: spec_fn(nat) -> int, k: nat) -> int {
    isum(
        128,
        |j: nat| f(2 * j + k % 2) * pow(17, (2 * bitreverse7(k / 2) + 1) * j),
    ) % 3329
}

pub open spec fn inverse_ntt(f: spec_fn(nat) -> int, k: nat) -> int {
    (512 * isum(
        128,
        |j: nat|
            f(2 * bitreverse7(j) + k % 2) * pow(1175, (2 * j + 1) * (k / 2)),
    )) % 3329
}

pub open spec fn avx2_forward_ntt(f: spec_fn(nat) -> int, k: nat) -> int {
    let r = (k / 16) % 2;
    let q = 16 * (k / 32) + k % 16;
    isum(
        128,
        |j: nat| f(2 * j + r) * pow(17, (2 * avx2_ntt_order(q) + 1) * j),
    ) % 3329
}

pub open spec fn avx2_inverse_ntt(f: spec_fn(nat) -> int, k: nat) -> int {
    (512 * isum(
        128,
        |j: nat|
            f(
                avx2_ntt_order_prime(j) / 16 * 32 + k % 2 * 16
                    + avx2_ntt_order_prime(j) % 16,
            ) * pow(1175, (2 * j + 1) * (k / 2)),
    )) % 3329
}

pub open spec fn mulcache(f: spec_fn(nat) -> int, k: nat) -> int {
    (f(2 * k + 1) * pow(17, 2 * bitreverse7(k) + 1)) % 3329
}

// mlkem_poly_mulcache_compute_avx2_asm.ml

pub open spec fn avx2_mulcache(f: spec_fn(nat) -> int, k: nat) -> int {
    let r = k / 64;
    let q = k % 64;
    let s = r * 128 + 32 * (q / 16) + q % 16 + 16;
    let t = 64 * r + 2 * (q / 32) + 4 * (q % 16);
    (f(s) * pow(17, 2 * bitreverse7(t) + 1)) % 3329
}

// Base multiplication, accumulated over K products and multiplied by
// `inverse_mod 3329 65536`, which is 169. HOL Light has one definition for each
// of K = 2, 3, 4 and lists the terms of the sum.

pub open spec fn accred(k: nat, product: spec_fn(nat) -> int) -> int {
    (169 * isum(k, product)) % 3329
}

// mlkem_polyvec_basemul_acc_montgomery_cached_k*_aarch64_asm.ml

pub open spec fn pmull(x0: int, x1: int, y0: int, y1: int) -> int {
    x1 * y1 + x0 * y0
}

// mlkem_polyvec_basemul_acc_montgomery_cached_k*_avx2_asm.ml

pub open spec fn pmul0(a: int, b: int, c: int, dz: int) -> int {
    b * dz + a * c
}

pub open spec fn pmul0_odd(a: int, b: int, c: int, dz: int) -> int {
    a * c - b * dz
}

pub open spec fn pmul1(a: int, b: int, c: int, d: int) -> int {
    b * c + a * d
}

// Compression; `d` is a suffix of the names in HOL Light.

pub open spec fn compress(d: nat, x: nat) -> nat {
    ((x * pow2(d) + 1664) / 3329) % pow2(d)
}

pub open spec fn decompress(d: nat, x: nat) -> nat {
    (x * 3329 + pow2((d - 1) as nat)) / pow2(d)
}

// Lists of words

/// The `width`-bit words of `l`, as one little-endian number.
pub open spec fn num_of_wordlist(width: nat, l: Seq<nat>) -> nat
    decreases l.len(),
{
    if l.len() == 0 {
        0
    } else {
        l[0] + pow2(width) * num_of_wordlist(width, l.drop_first())
    }
}

/// Whether `l` is a list of `width`-bit words.
pub open spec fn wordlist(width: nat, l: Seq<nat>) -> bool {
    forall|i: int| 0 <= i < l.len() ==> #[trigger] l[i] < pow2(width)
}

pub open spec fn bytelist(x: Seq<u8>) -> Seq<nat> {
    x.map_values(|v: u8| v as nat)
}

// The postconditions of theorems that are alike for both architectures

/// mlkem_reduce_avx2_asm.ml and mlkem_poly_reduce_aarch64_asm.ml
pub open spec fn reduce_post(x: Seq<i16>, z: Seq<i16>) -> bool {
    forall|i: nat| i < 256 ==>
        #[trigger] z[i as int] as int == ival(x)(i) % 3329
}

/// mlkem_tomont_avx2_asm.ml and mlkem_poly_tomont_aarch64_asm.ml
pub open spec fn tomont_post(x: Seq<i16>, z: Seq<i16>) -> bool {
    forall|i: nat| i < 256 ==> {
        &&& congruent(#[trigger] z[i as int] as int, tomont_3329(ival(x))(i))
        &&& -3328 <= z[i as int] <= 3328
    }
}

/// mlkem_rej_uniform_*_asm.ml
pub open spec fn rej_uniform_post(
    buf: Seq<u8>,
    z: Seq<i16>,
    count: usize,
) -> bool {
    forall|inlist: Seq<nat>|
        wordlist(12, inlist)
            && 8 * buf.len() == 12 * inlist.len()
            && #[trigger] num_of_wordlist(12, inlist)
                == num_of_wordlist(8, bytelist(buf))
        ==> {
        let accepted = inlist.filter(|v: nat| v < 3329);
        let outlist = if accepted.len() <= 256 {
            accepted
        } else {
            accepted.take(256)
        };
        &&& count == outlist.len()
        &&& forall|i: int| 0 <= i < count ==>
            #[trigger] z[i] == outlist[i]
    }
}

/// mlkem_poly_compress_d*_*_asm.ml
pub open spec fn compress_post(d: nat, x: Seq<i16>, z: Seq<u8>) -> bool {
    (forall|i: int| 0 <= i < 256 ==> 0 <= #[trigger] x[i] <= 3328)
        ==> num_of_wordlist(8, bytelist(z)) == num_of_wordlist(
        d,
        x.map_values(|v: i16| compress(d, v as nat)),
    )
}

/// mlkem_poly_decompress_d*_*_asm.ml
pub open spec fn decompress_post(d: nat, x: Seq<u8>, z: Seq<i16>) -> bool {
    forall|l: Seq<nat>|
        l.len() == 256 && wordlist(d, l)
            && #[trigger] num_of_wordlist(d, l)
                == num_of_wordlist(8, bytelist(x))
        ==> forall|i: int| 0 <= i < 256 ==> {
        &&& #[trigger] z[i] == decompress(d, l[i])
        &&& 0 <= z[i] < 3329
    }
}

} // verus!
