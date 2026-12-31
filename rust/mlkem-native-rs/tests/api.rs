// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! The tests of the bindings in `rust-bind/`, run on the Rust
//! implementation: both crates have the same API.

extern crate mlkem_native_rs as mlkem_native;

include!("../../../rust-bind/mlkem-native/tests/api.rs");
