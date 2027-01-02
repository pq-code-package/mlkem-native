// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// FIPS 203, Section 4.2.1: conversion between bits, bytes and integers modulo
// m, and compression.
//
// Integers modulo m = 2^d are given by their representative in 0 .. 2^d - 1,
// integers modulo q as `Zq`.

use crate::specs::algebra::*;
use vstd::prelude::*;

verus! {

// =============================================================================
// Bits, bytes and integers
// =============================================================================

/// The integer with the bits `b`, the least significant bit first: the sum of
/// b[j] * 2^j for all j
pub open spec fn bits_to_int(b: Seq<int>) -> int
    decreases b.len(),
{
    if b.len() == 0 {
        0
    } else {
        b[0] + 2 * bits_to_int(b.drop_first())
    }
}

/// Bit `j` of `a`
pub open spec fn int_bit(a: int, j: nat) -> int {
    a / pow2(j) as int % 2
}

/// Algorithm 3
pub open spec fn BitsToBytes(b: Seq<int>) -> Seq<u8> {
    Seq::new(b.len() / 8, |i: int| bits_to_int(b.subrange(8 * i, 8 * i + 8)) as u8)
}

/// Algorithm 4
pub open spec fn BytesToBits(B: Seq<u8>) -> Seq<int> {
    Seq::new(8 * B.len(), |k: int| int_bit(B[k / 8] as int, (k % 8) as nat))
}

/// Algorithm 5, for any number of integers
pub open spec fn ByteEncode_d(F: Seq<int>, d: nat) -> Seq<u8> {
    // Lines 1-7: b[i * d + j] is bit j of F[i].
    let b = Seq::new(F.len() * d, |k: int| int_bit(F[k / d as int], (k % d as int) as nat));
    BitsToBytes(b)  // Line 8
}

/// Algorithm 6
pub open spec fn ByteDecode_d(B: Seq<u8>, d: nat) -> Seq<int> {
    let m = if d < 12 { pow2(d) as int } else { 3329 };
    let b = BytesToBits(B);  // Line 1
    Seq::new(256, |i: int| bits_to_int(b.subrange(i * d, i * d + d)) % m)  // Lines 2-4
}

// =============================================================================
// Compression
// =============================================================================

/// `numerator / denominator`, rounded to the nearest integer; 1/2 is rounded up.
pub open spec fn round_div(numerator: int, denominator: int) -> int {
    (2 * numerator + denominator) / (2 * denominator)
}

/// Equation 4.7
pub open spec fn Compress_d(x: Zq, d: nat) -> int {
    round_div(pow2(d) * x.residue, 3329) % pow2(d) as int
}

/// Equation 4.8
pub open spec fn Decompress_d(y: int, d: nat) -> Zq {
    zq(round_div(3329 * y, pow2(d) as int))
}

// =============================================================================
// Polynomials and vectors (Section 2.4.8): element by element
// =============================================================================

pub open spec fn compress_polynomial(f: Polynomial, d: nat) -> Seq<int> {
    f.coefficients.map_values(|x: Zq| Compress_d(x, d))
}

pub open spec fn decompress_polynomial(F: Seq<int>, d: nat) -> Polynomial {
    Polynomial { coefficients: F.map_values(|y: int| Decompress_d(y, d)) }
}

pub open spec fn compress_vector<const K: usize>(f: PolyVec<K>, d: nat) -> Seq<Seq<int>> {
    f.polynomials.map_values(|p: Polynomial| compress_polynomial(p, d))
}

pub open spec fn decompress_vector<const K: usize>(F: Seq<Seq<int>>, d: nat) -> PolyVec<K> {
    PolyVec { polynomials: F.map_values(|p: Seq<int>| decompress_polynomial(p, d)) }
}

/// The encodings of the elements of `F`, one after the other
pub open spec fn encode_vector(F: Seq<Seq<int>>, d: nat) -> Seq<u8> {
    F.map_values(|f: Seq<int>| ByteEncode_d(f, d)).flatten()
}

/// The inverse operation, for `k` elements of 32 * d bytes
pub open spec fn decode_vector(B: Seq<u8>, d: nat, k: nat) -> Seq<Seq<int>> {
    Seq::new(k, |i: int| ByteDecode_d(B.subrange(i * (32 * d), i * (32 * d) + 32 * d), d))
}

/// The coefficients of `f` as integers in 0 .. q - 1
pub open spec fn residues(f: Polynomial) -> Seq<int> {
    f.coefficients.map_values(|x: Zq| x.residue)
}

/// The polynomial with the integers `F` modulo q as coefficients
pub open spec fn polynomial_from_ints(F: Seq<int>) -> Polynomial {
    Polynomial { coefficients: F.map_values(|x: int| zq(x)) }
}

/// ByteEncode_12 for a vector over the integers modulo q
pub open spec fn ByteEncode_12<const K: usize>(f: PolyVec<K>) -> Seq<u8> {
    encode_vector(f.polynomials.map_values(|p: Polynomial| residues(p)), 12)
}

/// ByteDecode_12 for a vector over the integers modulo q
pub open spec fn ByteDecode_12<const K: usize>(B: Seq<u8>) -> PolyVec<K> {
    PolyVec {
        polynomials: decode_vector(B, 12, K as nat).map_values(
            |F: Seq<int>| polynomial_from_ints(F),
        ),
    }
}

} // verus!
