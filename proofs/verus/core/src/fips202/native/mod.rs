// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Native Keccak interface; mirrors `mlkem/src/fips202/native/api.h`, which
//! has the specification of every function, and
//! `mlkem/src/fips202/native/auto.h`. The backends select their functions by
//! the `mlk_*` options that build.rs sets.

pub(crate) use crate::native::NativeResult;

#[allow(dead_code)]
mod default;

#[cfg(mlk_fips202_backend_aarch64)]
mod aarch64;
#[cfg(mlk_fips202_backend_aarch64)]
pub(crate) use aarch64::*;

#[cfg(mlk_fips202_backend_x86_64)]
mod x86_64;
#[cfg(mlk_fips202_backend_x86_64)]
pub(crate) use x86_64::*;

#[cfg(not(any(mlk_fips202_backend_aarch64, mlk_fips202_backend_x86_64)))]
pub(crate) use default::*;

#[cfg(all(test, any(mlk_fips202_backend_aarch64, mlk_fips202_backend_x86_64)))]
mod test;
