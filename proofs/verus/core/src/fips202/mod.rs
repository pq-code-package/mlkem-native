// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! FIPS 202; mirrors `mlkem/src/fips202/`.

#[allow(clippy::module_inception)]
pub(crate) mod fips202;
pub(crate) mod fips202x4;
pub(crate) mod keccakf1600;
#[allow(unsafe_code)]
pub(crate) mod native;
