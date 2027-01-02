// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// FIPS 203, Section 4.1: the hash functions, in terms of FIPS 202. Lengths are
// in bytes.

use crate::specs::fips202::{sha3_256, sha3_512, shake128, shake256};
use vstd::prelude::*;

verus! {

/// Equation 4.3
pub open spec fn PRF_eta(s: Seq<u8>, b: u8, eta: nat) -> Seq<u8> {
    shake256(s + seq![b], 64 * eta)
}

/// Equation 4.4
pub open spec fn H(s: Seq<u8>) -> Seq<u8> {
    sha3_256(s)
}

/// Equation 4.4
pub open spec fn J(s: Seq<u8>) -> Seq<u8> {
    shake256(s, 32)
}

/// Equation 4.5: the output is split into two parts of 32 bytes.
pub open spec fn G(c: Seq<u8>) -> (Seq<u8>, Seq<u8>) {
    let output = sha3_512(c);
    (output.subrange(0, 32), output.subrange(32, 64))
}

/// The first `length` bytes that XOF.Squeeze returns after `B` is absorbed
/// (Equation 4.6, Algorithm 2).
pub open spec fn XOF(B: Seq<u8>, length: nat) -> Seq<u8> {
    shake128(B, length)
}

} // verus!
