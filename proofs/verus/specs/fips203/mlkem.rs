// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// FIPS 203, Sections 6 and 7: ML-KEM with given random bytes, and the checks of
// its inputs.

use crate::specs::fips203::encoding::{ByteDecode_12, ByteEncode_12};
use crate::specs::fips203::hash::{G, H, J};
use crate::specs::fips203::pke::{ek_seed, K_PKE_Decrypt, K_PKE_Encrypt, K_PKE_KeyGen};
use vstd::prelude::*;

verus! {

/// Algorithm 16. Returns (ek, dk).
pub open spec fn ML_KEM_KeyGen_internal<const K: usize>(
    d: Seq<u8>,
    z: Seq<u8>,
    eta1: nat,
) -> (Seq<u8>, Seq<u8>) {
    let (ek_PKE, dk_PKE) = K_PKE_KeyGen::<K>(d, eta1);  // Line 1
    let ek = ek_PKE;  // Line 2
    let dk = dk_PKE + ek + H(ek) + z;  // Line 3
    (ek, dk)
}

/// Algorithm 17. Returns (K, c).
pub open spec fn ML_KEM_Encaps_internal<const K: usize>(
    ek: Seq<u8>,
    m: Seq<u8>,
    eta1: nat,
    eta2: nat,
    du: nat,
    dv: nat,
) -> (Seq<u8>, Seq<u8>) {
    let (key, r) = G(m + H(ek));  // Line 1; `key` is K.
    let c = K_PKE_Encrypt::<K>(ek, m, r, eta1, eta2, du, dv);  // Line 2
    (key, c)
}

/// The seed ρ in a decapsulation key, which contains the encapsulation key
/// (Algorithm 18, Line 2)
pub open spec fn dk_seed<const K: usize>(dk: Seq<u8>) -> Seq<u8> {
    ek_seed::<K>(dk.subrange(384 * K, 768 * K + 32))
}

/// Algorithm 18
pub open spec fn ML_KEM_Decaps_internal<const K: usize>(
    dk: Seq<u8>,
    c: Seq<u8>,
    eta1: nat,
    eta2: nat,
    du: nat,
    dv: nat,
) -> Seq<u8> {
    let dk_PKE = dk.subrange(0, 384 * K);  // Line 1
    let ek_PKE = dk.subrange(384 * K, 768 * K + 32);  // Line 2
    let h = dk.subrange(768 * K + 32, 768 * K + 64);  // Line 3
    let z = dk.subrange(768 * K + 64, 768 * K + 96);  // Line 4
    let m = K_PKE_Decrypt::<K>(dk_PKE, c, du, dv);  // Line 5
    let (key, r) = G(m + h);  // Line 6; `key` is K'.
    let key_bar = J(z + c);  // Line 7
    let c_new = K_PKE_Encrypt::<K>(ek_PKE, m, r, eta1, eta2, du, dv);  // Line 8; c'
    if c != c_new { key_bar } else { key }  // Lines 9-12
}

/// Section 7.2: the type check and the modulus check of an encapsulation key
pub open spec fn encapsulation_key_check<const K: usize>(ek: Seq<u8>) -> bool {
    let encoded = ek.subrange(0, 384 * K);
    &&& ek.len() == 384 * K + 32
    &&& encoded == ByteEncode_12(ByteDecode_12::<K>(encoded))  // Equation 7.1
}

/// Section 7.3: the type check and the hash check of a decapsulation key
pub open spec fn decapsulation_key_check<const K: usize>(dk: Seq<u8>) -> bool {
    &&& dk.len() == 768 * K + 96
    &&& H(dk.subrange(384 * K, 768 * K + 32))  // Equation 7.2
        == dk.subrange(768 * K + 32, 768 * K + 64)
}

} // verus!
