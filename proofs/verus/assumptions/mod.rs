// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// What the proofs take on trust, besides Verus and its standard library.
// `verus-strip check` rejects assumptions anywhere else.

pub(crate) mod hol_light;
pub(crate) mod runtime;

// The assembly of the backend that build.rs selects. Each of these modules
// has the same interface; the proofs refer to it as `backend`.

#[cfg(mlk_arith_backend_aarch64)]
#[path = "aarch64.rs"]
pub(crate) mod backend;
#[cfg(mlk_arith_backend_x86_64_default)]
#[path = "x86_64.rs"]
pub(crate) mod backend;
#[cfg(not(any(mlk_arith_backend_aarch64, mlk_arith_backend_x86_64_default)))]
#[path = "none.rs"]
pub(crate) mod backend;
