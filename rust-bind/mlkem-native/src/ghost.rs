// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! The ghost-code macros of Verus, for Cargo builds: there they expand to
//! nothing. Verus builds use Verus's own macros instead.

#[cfg(not(verus_keep_ghost))]
#[allow(unused_macros)]
macro_rules! proof {
    ($($tokens:tt)*) => {};
}

#[cfg(not(verus_keep_ghost))]
#[allow(unused_macros)]
macro_rules! proof_with {
    ($($tokens:tt)*) => {};
}

#[cfg(not(verus_keep_ghost))]
#[allow(unused_macros)]
macro_rules! proof_decl {
    ($($tokens:tt)*) => {};
}
