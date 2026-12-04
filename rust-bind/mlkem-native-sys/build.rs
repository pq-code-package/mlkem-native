// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

use std::env;
use std::path::PathBuf;

const LEVELS: [(&str, u16); 3] = [
    ("CARGO_FEATURE_MLKEM512", 512),
    ("CARGO_FEATURE_MLKEM768", 768),
    ("CARGO_FEATURE_MLKEM1024", 1024),
];

/// Whether a Cargo feature (`CARGO_FEATURE_*`) or a `--cfg` option of the
/// target (`CARGO_CFG_*`) is set.
fn feature(name: &str) -> bool {
    env::var_os(name).is_some()
}

fn enabled_levels() -> Vec<u16> {
    LEVELS
        .iter()
        .filter_map(|(feature_name, level)| feature(feature_name).then_some(*level))
        .collect()
}

/// Translate Rust target features into the C compiler flags that make
/// mlkem/src/sys.h select the matching native backends. cc does not pass
/// Rust target features to the C compiler. Keep this in sync with the
/// `AUTO=1` flags in test/mk/auto.mk.
///
/// powerpc64le needs no flags: C compilers for that target default to
/// POWER8 and define the AltiVec, VSX and POWER8 vector macros that
/// sys.h checks. Stable Rust does not expose those target features.
fn configure_native_target(build: &mut cc::Build) {
    let architecture = env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();

    match architecture.as_str() {
        "x86_64" => {
            let avx2 = has_target_feature("avx2");
            let bmi2 = has_target_feature("bmi2");
            let popcnt = has_target_feature("popcnt");
            if avx2 && bmi2 && popcnt {
                build
                    .flag_if_supported("-mavx2")
                    .flag_if_supported("-mbmi2")
                    .flag_if_supported("-mpopcnt");
                // The AVX-512 FIPS202 backend. -mavx512f implies AVX2, so
                // only enable it on top of the complete AVX2 feature set.
                if has_target_feature("avx512f")
                    && has_target_feature("avx512vl")
                    && has_target_feature("avx512dq")
                {
                    build
                        .flag_if_supported("-mavx512f")
                        .flag_if_supported("-mavx512vl")
                        .flag_if_supported("-mavx512dq")
                        // Keep the compiler from emitting 512-bit
                        // instructions in the C code; see test/mk/auto.mk.
                        .flag_if_supported("-mprefer-vector-width=256")
                        .flag_if_supported("-mmove-max=256")
                        .flag_if_supported("-mstore-max=256");
                }
            } else if avx2 {
                println!(
                    "cargo:warning=the x86-64 backend requires avx2, bmi2, and popcnt; using portable C"
                );
            }
        }
        "aarch64" if has_target_feature("sha3") => {
            build.flag_if_supported("-march=armv8.4-a+sha3");
        }
        "riscv64" if has_target_feature("v") => {
            build.flag_if_supported("-march=rv64gcv");
        }
        _ => {}
    }
}

fn has_target_feature(name: &str) -> bool {
    env::var("CARGO_CFG_TARGET_FEATURE")
        .unwrap_or_default()
        .split(',')
        .any(|item| item == name)
}

/// AArch64 targets without `neon`, such as `aarch64-unknown-none-softfloat`,
/// are for code that must not touch the FP/SIMD registers, for example
/// kernels and firmware.
fn aarch64_without_neon() -> bool {
    env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default() == "aarch64"
        && !has_target_feature("neon")
}

fn native_supported_for_target() -> bool {
    let architecture = env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
    let environment = env::var("CARGO_CFG_TARGET_ENV").unwrap_or_default();
    let endianness = env::var("CARGO_CFG_TARGET_ENDIAN").unwrap_or_default();

    if environment == "msvc" || aarch64_without_neon() {
        return false;
    }

    matches!(architecture.as_str(), "aarch64" | "x86_64" | "riscv64")
        || (architecture == "powerpc64" && endianness == "little")
}

fn main() {
    let manifest_dir =
        PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").expect("missing manifest directory"));
    // `mlkem` is a symlink to the repository's `mlkem/`; `cargo package`
    // copies its contents into the packaged crate.
    let mlkem_dir = manifest_dir.join("mlkem");
    let config_dir = manifest_dir.join("c");

    println!("cargo:rerun-if-changed={}", config_dir.display());
    println!("cargo:rerun-if-changed=build.rs");

    // The library and its symbols carry the semver-compatible part of the
    // crate version (0.1 for 0.1.x, 1 for 1.x.y), so that two incompatible
    // releases can be linked into one program; `links` must say the same.
    // Cargo never links two compatible releases into one program.
    let major = env::var("CARGO_PKG_VERSION_MAJOR").expect("missing package version");
    let minor = env::var("CARGO_PKG_VERSION_MINOR").expect("missing package version");
    let library = if major == "0" {
        format!("mlkem_native_rs_0_{minor}")
    } else {
        format!("mlkem_native_rs_{major}")
    };
    assert_eq!(
        env::var("CARGO_MANIFEST_LINKS").ok().as_deref(),
        Some(library.as_str()),
        "the `links` key of mlkem-native-sys must be `{library}`"
    );
    // The C symbols and the link names in src/lib.rs start with this prefix.
    let prefix = format!("{library}_mlkem");
    println!("cargo:rustc-env=RUST_BIND_NAMESPACE_PREFIX={prefix}");

    // Without a level or an operation, the crate declares no C function, so
    // there is nothing to build.
    let levels = enabled_levels();
    let operations = [
        "CARGO_FEATURE_KEYGEN",
        "CARGO_FEATURE_ENCAPSULATE",
        "CARGO_FEATURE_DECAPSULATE",
    ];
    if levels.is_empty() || !operations.iter().any(|name| feature(name)) {
        return;
    }

    assert!(
        mlkem_dir.join("mlkem_native.c").is_file(),
        "mlkem-native source directory is missing mlkem_native.c: {}",
        mlkem_dir.display()
    );
    println!("cargo:rerun-if-changed={}", mlkem_dir.display());

    let no_asm = feature("CARGO_CFG_MLKEM_NATIVE_NO_ASM");
    let requested_native = feature("CARGO_FEATURE_NATIVE");
    let native = requested_native && !no_asm && native_supported_for_target();
    if requested_native && !no_asm && !native {
        println!("cargo:warning=native backends are unavailable for this target; using portable C");
    }

    // The C is always built with the generated mlkem_native_rs_config.h;
    // only the Cargo features and `--cfg` options below change it.
    let mut build = cc::Build::new();
    build
        .include(&mlkem_dir)
        .include(&config_dir)
        .file(config_dir.join("mlkem_native_rs.c"))
        .define("MLK_CONFIG_FILE", Some("\"mlkem_native_rs_config.h\""))
        .define("RUST_BIND_NAMESPACE_PREFIX", Some(prefix.as_str()))
        .warnings(false)
        .flag_if_supported("-std=c99")
        // Probe each stack page of a large stack frame, so that a stack
        // overflow hits the guard page instead of jumping past it.
        .flag_if_supported("-fstack-clash-protection");
    if aarch64_without_neon() {
        // Keep the C compiler off the FP/SIMD registers as well. A compiler
        // without this flag must fail the build rather than emit SIMD code.
        build.flag("-mgeneral-regs-only");
    }

    for level in &levels {
        let level_define = format!("RUST_BIND_CONFIG_MLKEM{level}");
        build.define(&level_define, None);
    }
    if feature("CARGO_FEATURE_KEYGEN") {
        build.define("RUST_BIND_CONFIG_KEYGEN", None);
    }
    if feature("CARGO_FEATURE_ENCAPSULATE") {
        build.define("RUST_BIND_CONFIG_ENCAPSULATE", None);
    }
    if feature("CARGO_FEATURE_DECAPSULATE") {
        build.define("RUST_BIND_CONFIG_DECAPSULATE", None);
    }
    if feature("CARGO_CFG_MLKEM_NATIVE_SERIAL_FIPS202") {
        build.define("RUST_BIND_CONFIG_SERIAL_FIPS202", None);
    }
    if no_asm {
        build.define("RUST_BIND_CONFIG_NO_ASM", None);
    }
    // mlkem_native_rs_config.h enables the native backends exactly when
    // RUST_BIND_CONFIG_NATIVE is defined, so define it together with
    // compiling the assembly.
    if native {
        build.define("RUST_BIND_CONFIG_NATIVE", None);
        configure_native_target(&mut build);
        build.file(config_dir.join("mlkem_native_rs.S"));
    }

    build.compile(&library);
}
