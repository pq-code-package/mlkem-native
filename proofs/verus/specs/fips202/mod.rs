// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// FIPS 202, Sections 6.1 and 6.2: the SHA-3 functions, for messages and outputs
// that consist of whole bytes. The arguments are the rate in bytes, 200 - 2 * 32
// for SHA3-256, for example, and the byte with the bits that are appended to the
// message; see `keccak_absorb_padding`.

pub mod keccak;

use crate::specs::fips202::keccak::{keccak_absorb_once, keccak_squeeze_bytes};
use vstd::prelude::*;

verus! {

pub open spec fn sha3_256(input: Seq<u8>) -> Seq<u8> {
    keccak_squeeze_bytes(keccak_absorb_once(input, 136, 0x06), 136, 32)
}

pub open spec fn sha3_512(input: Seq<u8>) -> Seq<u8> {
    keccak_squeeze_bytes(keccak_absorb_once(input, 72, 0x06), 72, 64)
}

/// The first `output_length` bytes
pub open spec fn shake128(input: Seq<u8>, output_length: nat) -> Seq<u8> {
    keccak_squeeze_bytes(keccak_absorb_once(input, 168, 0x1f), 168, output_length)
}

/// The first `output_length` bytes
pub open spec fn shake256(input: Seq<u8>, output_length: nat) -> Seq<u8> {
    keccak_squeeze_bytes(keccak_absorb_once(input, 136, 0x1f), 136, output_length)
}

} // verus!
