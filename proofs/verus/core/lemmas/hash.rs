// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Lengths and prefixes of the hash functions of FIPS 202 and FIPS 203.

use crate::lemmas::sponge::*;
use crate::specs::fips202::*;
use crate::specs::fips202::keccak::*;
use crate::specs::fips203::hash::*;
use vstd::prelude::*;

verus! {

pub(crate) proof fn shake128_len(input: Seq<u8>, output_length: nat)
    ensures
        shake128(input, output_length).len() == output_length,
{
    keccak_absorb_once_len(input, 168, 0x1fu8);
    keccak_squeeze_bytes_len(
        keccak_absorb_once(input, 168, 0x1fu8),
        168,
        output_length,
    );
}

pub(crate) proof fn shake128_blocks(input: Seq<u8>, blocks: nat)
    ensures
        shake128(input, blocks * 168)
            == keccak_squeeze_blocks(
                keccak_absorb_once(input, 168, 0x1fu8),
                168,
                blocks,
            ),
{
    keccak_absorb_once_len(input, 168, 0x1fu8);
    keccak_squeeze_bytes_blocks(
        keccak_absorb_once(input, 168, 0x1fu8),
        168,
        blocks,
        0,
    );
}

pub(crate) proof fn shake128_blocks_append(
    input: Seq<u8>,
    first: nat,
    second: nat,
)
    ensures
        shake128(input, (first + second) * 168)
            == shake128(input, first * 168)
                + keccak_squeeze_blocks(
                    keccak_permute_blocks(
                        keccak_absorb_once(input, 168, 0x1fu8),
                        first,
                    ),
                    168,
                    second,
                ),
{
    let state = keccak_absorb_once(input, 168, 0x1fu8);
    shake128_blocks(input, first + second);
    shake128_blocks(input, first);
    keccak_absorb_once_len(input, 168, 0x1fu8);
    keccak_squeeze_blocks_append(
        state,
        168,
        first,
        second,
    );
}

pub(crate) proof fn shake128_prefix(
    input: Seq<u8>,
    short: nat,
    long: nat,
)
    requires
        short <= long,
    ensures
        shake128(input, long).subrange(0, short as int)
            == shake128(input, short),
{
    keccak_absorb_once_len(input, 168, 0x1fu8);
    keccak_squeeze_bytes_prefix(
        keccak_absorb_once(input, 168, 0x1fu8),
        168,
        short,
        long,
    );
}

pub(crate) proof fn shake256_len(input: Seq<u8>, output_length: nat)
    ensures
        shake256(input, output_length).len() == output_length,
{
    keccak_absorb_once_len(input, 136, 0x1fu8);
    keccak_squeeze_bytes_len(
        keccak_absorb_once(input, 136, 0x1fu8),
        136,
        output_length,
    );
}

pub(crate) proof fn sha3_256_len(input: Seq<u8>)
    ensures
        sha3_256(input).len() == 32,
{
    keccak_absorb_once_len(input, 136, 0x06u8);
    keccak_squeeze_bytes_len(
        keccak_absorb_once(input, 136, 0x06u8),
        136,
        32,
    );
}

pub(crate) proof fn sha3_512_len(input: Seq<u8>)
    ensures
        sha3_512(input).len() == 64,
{
    keccak_absorb_once_len(input, 72, 0x06u8);
    keccak_squeeze_bytes_len(
        keccak_absorb_once(input, 72, 0x06u8),
        72,
        64,
    );
}

/// Without revealing the definitions of the hash functions
pub(crate) proof fn hash_len(input: Seq<u8>)
    ensures
        H(input).len() == 32,
        G(input).0.len() == 32,
        G(input).1.len() == 32,
        sha3_512(input) == G(input).0 + G(input).1,
        J(input).len() == 32,
{
    sha3_256_len(input);
    sha3_512_len(input);
    shake256_len(input, 32);
    assert(sha3_512(input) =~= G(input).0 + G(input).1);
}

} // verus!
