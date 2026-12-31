// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

use std::env;

/// Fails the build for a `--cfg mlkem_native_*` option that Cargo.toml does
/// not list. The compiler checks only the names that the source uses, so a
/// misspelt option on the command line would silently build the default.
fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=Cargo.toml");
    let manifest = include_str!("Cargo.toml");
    for (name, _) in env::vars_os() {
        let Some(cfg) = name.to_str().and_then(|n| n.strip_prefix("CARGO_CFG_")) else {
            continue;
        };
        let cfg = cfg.to_lowercase();
        assert!(
            !cfg.starts_with("mlkem_native_") || manifest.contains(&format!("'cfg({cfg})'")),
            "unknown --cfg {cfg}: see check-cfg in Cargo.toml of mlkem-native-rs"
        );
    }
}
