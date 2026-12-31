// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Parameters that depend on the parameter set; the second part of
//! `mlkem/src/params.h`. Compiled once per parameter set.

use super::MLK_CONFIG_PARAMETER_SET;
use crate::params::*;
#[cfg(verus_only)]
use vstd::prelude::*;

#[cfg(verus_only)]
verus! {

broadcast use crate::lemmas::bounds::small_product_bound;

} // verus!

#[verus_verify]
pub const MLKEM_K: usize = if MLK_CONFIG_PARAMETER_SET == 512 {
    2
} else if MLK_CONFIG_PARAMETER_SET == 768 {
    3
} else {
    4
};

const _: () = assert!(
    matches!(MLK_CONFIG_PARAMETER_SET, 512 | 768 | 1024),
    "Invalid value for MLK_CONFIG_PARAMETER_SET. Must be 512, 768, or 1024."
);

#[verus_verify]
pub const MLKEM_POLYVECBYTES: usize = MLKEM_K * MLKEM_POLYBYTES;

#[verus_verify]
pub const MLKEM_ETA1: usize = if MLKEM_K == 2 { 3 } else { 2 };
#[verus_verify]
pub const MLKEM_DU: usize = if MLKEM_K == 4 { 11 } else { 10 };
#[verus_verify]
pub const MLKEM_DV: usize = if MLKEM_K == 4 { 5 } else { 4 };
#[verus_verify]
pub const MLKEM_POLYCOMPRESSEDBYTES_DU: usize = MLKEM_DU * MLKEM_N / 8;
#[verus_verify]
pub const MLKEM_POLYCOMPRESSEDBYTES_DV: usize = MLKEM_DV * MLKEM_N / 8;
#[verus_verify]
pub const MLKEM_POLYVECCOMPRESSEDBYTES_DU: usize = MLKEM_K * MLKEM_POLYCOMPRESSEDBYTES_DU;

#[verus_verify]
pub const MLKEM_INDCPA_PUBLICKEYBYTES: usize = MLKEM_POLYVECBYTES + MLKEM_SYMBYTES;
#[verus_verify]
pub const MLKEM_INDCPA_SECRETKEYBYTES: usize = MLKEM_POLYVECBYTES;
#[verus_verify]
pub const MLKEM_INDCPA_BYTES: usize =
    MLKEM_POLYVECCOMPRESSEDBYTES_DU + MLKEM_POLYCOMPRESSEDBYTES_DV;

/// Size in bytes of a public key.
#[verus_verify]
pub const MLKEM_INDCCA_PUBLICKEYBYTES: usize = MLKEM_INDCPA_PUBLICKEYBYTES;
/// Size in bytes of a secret key.
/* 32 bytes of additional space to save H(pk) */
#[verus_verify]
pub const MLKEM_INDCCA_SECRETKEYBYTES: usize =
    MLKEM_INDCPA_SECRETKEYBYTES + MLKEM_INDCPA_PUBLICKEYBYTES + 2 * MLKEM_SYMBYTES;
/// Size in bytes of a ciphertext.
#[verus_verify]
pub const MLKEM_INDCCA_CIPHERTEXTBYTES: usize = MLKEM_INDCPA_BYTES;
