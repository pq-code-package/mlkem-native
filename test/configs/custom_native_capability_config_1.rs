// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// WARNING: This file is auto-generated from scripts/autogen
//          in the mlkem-native repository.
//          Do not modify it directly.

/// Claims every CPU feature.
#[no_mangle]
extern "Rust" fn mlkem_native_check_capability(_cap: SysCap) -> bool {
    true
}
