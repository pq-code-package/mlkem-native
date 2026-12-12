// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Links the startup code, semihosting and linker script of the C
//! bare-metal platform `aarch64-virt`. On other targets, src/main.rs is a
//! stub that needs none of them.

use std::env;
use std::path::PathBuf;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
    let os = env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    if arch != "aarch64" || os != "none" {
        return;
    }

    let platform =
        PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").expect("missing manifest directory"))
            .join("platform");
    println!("cargo:rerun-if-changed={}", platform.display());

    // The flags of platform.mk that matter here: freestanding C, and no
    // unaligned accesses, which fault with the MMU off.
    let mut build = cc::Build::new();
    build
        .file(platform.join("startup.S"))
        .file(platform.join("semihosting.c"))
        .flag("-ffreestanding")
        .flag("-mstrict-align")
        .warnings(false);
    let target_features = env::var("CARGO_CFG_TARGET_FEATURE").unwrap_or_default();
    if !target_features.split(',').any(|feature| feature == "neon") {
        build.flag("-mgeneral-regs-only");
    }
    // Objects rather than an archive: nothing in Rust refers to `_start`,
    // so the linker would not take it from an archive.
    for object in build.compile_intermediates() {
        println!("cargo:rustc-link-arg-bins={}", object.display());
    }
    println!(
        "cargo:rustc-link-arg-bins=-T{}",
        platform.join("virt.ld").display()
    );
}
