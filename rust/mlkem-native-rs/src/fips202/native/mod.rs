// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Native Keccak interface; mirrors `mlkem/src/fips202/native/api.h`, which
//! has the specification of every function.

pub(crate) use crate::native::NativeResult;

mod default;
pub(crate) use default::*;
