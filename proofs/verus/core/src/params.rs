// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Parameters that do not depend on the parameter set; the first part of
//! `mlkem/src/params.h`. See `params_k.rs` for the others.

#[cfg(verus_only)]
use vstd::prelude::*;

#[verus_verify]
pub const MLKEM_N: usize = 256;
#[verus_verify]
pub(crate) const MLKEM_Q: i32 = 3329;
#[verus_verify]
pub(crate) const MLKEM_Q_HALF: i32 = (MLKEM_Q + 1) / 2; /* 1665 */
#[verus_verify]
pub(crate) const MLKEM_UINT12_LIMIT: i32 = 4096;

/// Size in bytes of hashes, and seeds.
#[verus_verify]
pub const MLKEM_SYMBYTES: usize = 32;
/// Size in bytes of the shared key.
#[verus_verify]
pub const MLKEM_SSBYTES: usize = 32;

#[verus_verify]
pub const MLKEM_POLYBYTES: usize = 384;

#[verus_verify]
pub(crate) const MLKEM_POLYCOMPRESSEDBYTES_D4: usize = 128;
#[verus_verify]
pub(crate) const MLKEM_POLYCOMPRESSEDBYTES_D5: usize = 160;
#[verus_verify]
pub(crate) const MLKEM_POLYCOMPRESSEDBYTES_D10: usize = 320;
#[verus_verify]
pub(crate) const MLKEM_POLYCOMPRESSEDBYTES_D11: usize = 352;

#[verus_verify]
pub(crate) const MLKEM_ETA2: usize = 2;

#[verus_verify]
pub(crate) const MLKEM_INDCPA_MSGBYTES: usize = MLKEM_SYMBYTES;
