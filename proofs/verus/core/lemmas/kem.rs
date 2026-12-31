// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Lemmas for kem.rs.

use crate::lemmas::hash::*;
use crate::lemmas::kpke::*;
use crate::specs::fips203::hash::*;
use crate::specs::fips203::mlkem::*;
use crate::specs::fips203::pke::*;
use vstd::prelude::*;

verus! {

/// Algorithm 16, Line 3: the parts of a decapsulation key. Both keys contain
/// the seed from which key generation sampled the matrix.
pub(crate) proof fn keygen_parts<const K: usize>(
    d: Seq<u8>,
    z: Seq<u8>,
    eta1: nat,
    ek: Seq<u8>,
    dk: Seq<u8>,
)
    requires
        ek.len() == 384 * K + 32,
        dk.len() == 768 * K + 96,
        ek == K_PKE_KeyGen::<K>(d, eta1).0,
        dk.subrange(0, 384 * K) == K_PKE_KeyGen::<K>(d, eta1).1,
        dk.subrange(384 * K, 768 * K + 32) == ek,
        dk.subrange(768 * K + 32, 768 * K + 64) == H(ek),
        dk.subrange(768 * K + 64, 768 * K + 96) == z,
    ensures
        (ek, dk) == ML_KEM_KeyGen_internal::<K>(d, z, eta1),
        ek_seed::<K>(ek) == keygen_seed::<K>(d),
        dk_seed::<K>(dk) == keygen_seed::<K>(d),
{
    assert(dk =~= dk.subrange(0, 384 * K) + dk.subrange(384 * K, 768 * K + 32)
        + dk.subrange(768 * K + 32, 768 * K + 64) + dk.subrange(768 * K + 64, 768 * K + 96));
    kpke_keygen_seed::<K>(d, eta1);
}

} // verus!
