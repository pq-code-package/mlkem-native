// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Rust implementation of ML-KEM (FIPS 203), which mirrors the C code in
//! `mlkem/src/` file by file and function by function.

#![no_std]
#![cfg_attr(verus_only, feature(proc_macro_hygiene))]
#![cfg_attr(verus_only, allow(dead_code, unused_imports, unused_variables, non_snake_case))]
#![deny(unsafe_code)]
// Without some operations or parameter sets, internal functions are unused.
// C removes them with `#if`; here, the compiler does.
#![cfg_attr(
    not(all(
        feature = "mlkem512",
        feature = "mlkem768",
        feature = "mlkem1024",
        feature = "keygen",
        feature = "encapsulate",
        feature = "decapsulate"
    )),
    allow(dead_code, unused_imports)
)]
// The loops are written as in the C code.
#![allow(clippy::needless_range_loop, clippy::explicit_counter_loop)]
// mlkem{512,768,1024}.rs compile the same files for each parameter set.
#![allow(clippy::duplicate_mod)]

#[cfg(verus_only)]
use vstd::prelude::*;

#[cfg(verus_only)]
#[path = "../../assumptions/mod.rs"]
mod assumptions;
#[cfg(verus_only)]
#[path = "../lemmas/mod.rs"]
mod lemmas;
#[cfg(verus_only)]
#[path = "../../specs/mod.rs"]
mod specs;
#[cfg(verus_only)]
#[path = "../../toplevel.rs"]
mod toplevel;

#[allow(unsafe_code)]
pub mod capability;
#[cfg(feature = "capi")]
#[allow(unsafe_code)]
pub mod capi;
mod common;
mod compress;
// Generated, and not laid out as rustfmt would.
#[rustfmt::skip]
pub mod config;
mod debug;
mod fips202;
#[allow(unsafe_code)]
mod native;
mod params;
mod poly;
#[cfg(feature = "randomized")]
#[allow(unsafe_code)]
mod randombytes;
mod sampling;
mod symmetric;
#[allow(unsafe_code)]
mod verify;
mod zetas;

#[cfg(feature = "mlkem1024")]
pub mod mlkem1024;
#[cfg(feature = "mlkem512")]
pub mod mlkem512;
#[cfg(feature = "mlkem768")]
pub mod mlkem768;

pub use common::Error;
pub use params::{MLKEM_SSBYTES, MLKEM_SYMBYTES};

// The code that a test configuration supplies; see rust/scripts/build.
#[cfg(all(test, any(mlkem_native_custom_zeroize, mlkem_native_custom_capability)))]
#[allow(unsafe_code)]
mod hooks {
    #[allow(unused_imports)]
    use crate::capability::SysCap;
    include!(env!("RUST_TEST_HOOKS"));
}
