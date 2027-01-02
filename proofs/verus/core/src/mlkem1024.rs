// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! ML-KEM-1024.
//!
//! Compiles the level-specific sources for this parameter set. This is the
//! counterpart of a C build with `MLK_CONFIG_PARAMETER_SET=1024`, and has
//! the choices that C makes with `#if` where the types depend on them.

#[cfg(verus_only)]
use vstd::prelude::*;

#[verus_verify]
#[doc(hidden)]
pub const MLK_CONFIG_PARAMETER_SET: usize = 1024;

#[path = "api.rs"]
mod api;
#[path = "indcpa.rs"]
mod indcpa;
#[path = "kem.rs"]
mod kem;
#[path = "params_k.rs"]
mod params_k;
#[path = "poly_k.rs"]
pub(crate) mod poly_k;

use crate::compress::{
    poly_compress_d11 as poly_compress_du, poly_compress_d5 as poly_compress_dv,
    poly_decompress_d11 as poly_decompress_du, poly_decompress_d5 as poly_decompress_dv,
};
use crate::native::polyvec_basemul_acc_montgomery_cached_k4_native as polyvec_basemul_acc_montgomery_cached_k_native;
use crate::sampling::poly_cbd2 as poly_cbd_eta1;

pub use api::*;
#[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
pub use kem::*;
pub use params_k::{
    MLKEM_INDCCA_CIPHERTEXTBYTES, MLKEM_INDCCA_PUBLICKEYBYTES, MLKEM_INDCCA_SECRETKEYBYTES,
};
