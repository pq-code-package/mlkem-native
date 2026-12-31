// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Native arithmetic interface; mirrors `mlkem/src/native/api.h`, which has
//! the specification of every function, and `mlkem/src/native/meta.h`, which
//! selects the backend. build.rs sets the `mlk_*` options.

#[cfg(verus_only)]
use vstd::prelude::*;

/// Result of a native function; `MLK_NATIVE_FUNC_SUCCESS` and `MLK_NATIVE_FUNC_FALLBACK` in C.
#[verus_verify]
#[cfg_attr(verus_only, derive(Structural))]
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

// Without a backend, this is unused.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[allow(dead_code, unused_imports, unused_macros)]
pub(crate) mod asm;

#[cfg(mlk_arith_backend_aarch64)]
mod aarch64;
#[cfg(mlk_arith_backend_aarch64)]
pub(crate) use aarch64::*;

#[cfg(mlk_arith_backend_x86_64_default)]
mod x86_64;
#[cfg(mlk_arith_backend_x86_64_default)]
pub(crate) use x86_64::*;

#[allow(dead_code)]
mod default;
#[cfg(not(any(mlk_arith_backend_aarch64, mlk_arith_backend_x86_64_default)))]
pub(crate) use default::*;

#[cfg(all(test, any(mlk_arith_backend_aarch64, mlk_arith_backend_x86_64_default)))]
mod test;
