// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Native arithmetic interface; mirrors `mlkem/src/native/api.h`, which has
//! the specification of every function.

/// Result of a native function; `MLK_NATIVE_FUNC_SUCCESS` and `MLK_NATIVE_FUNC_FALLBACK` in C.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[must_use]
#[allow(dead_code)]
pub(crate) enum NativeResult {
    /// The native code ran.
    Success,
    /// The target or the parameters are unsupported, and nothing was
    /// written; the frontend falls back to the portable implementation.
    Fallback,
}

mod default;
pub(crate) use default::*;
