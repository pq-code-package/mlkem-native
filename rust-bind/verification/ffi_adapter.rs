// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Verus crate root for the production sources. It includes the sys crate and
// the safe crate unchanged and supplies a stand-in for the `zeroize` crate.

#![allow(dead_code)]
#![allow(unexpected_cfgs)]
#![feature(proc_macro_hygiene)]

use vstd::prelude::*;

extern crate self as zeroize;

verus! {

pub trait Zeroize {
    fn zeroize(&mut self);
}

pub trait ZeroizeOnDrop {}

// Has no `ensures`: Verus learns nothing about the cleared bytes.
impl<const N: usize> Zeroize for [u8; N] {
    #[verifier::external_body]
    fn zeroize(&mut self) {
        unimplemented!()
    }
}

}

// The sys crate, at the root and under its own name, so the safe crate's
// `mlkem_native_sys::...` paths are the same as in Cargo builds.
#[path = "../mlkem-native-sys/src/lib.rs"]
mod sys;
pub use sys::*;
extern crate self as mlkem_native_sys;

#[path = "../mlkem-native/src/lib.rs"]
mod binding;

fn main() {}
