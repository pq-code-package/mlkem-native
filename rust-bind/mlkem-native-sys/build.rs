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

/// The `--cfg` options of the C build.
const CFG_OPTIONS: [&str; 2] = ["mlkem_native_no_asm", "mlkem_native_serial_fips202"];

/// Fails the build for any other `--cfg mlkem_native_*` option, such as a
/// misspelt one, which would otherwise build the default configuration.
fn check_cfg_options() {
    for (name, _) in env::vars_os() {
        let Some(cfg) = name
            .to_str()
            .and_then(|name| name.strip_prefix("CARGO_CFG_"))
        else {
            continue;
        };
        let cfg = cfg.to_lowercase();
        assert!(
            !cfg.starts_with("mlkem_native_") || CFG_OPTIONS.contains(&cfg.as_str()),
            "unknown --cfg {cfg}: mlkem-native-sys knows only {}",
            CFG_OPTIONS.join(" and ")
        );
    }
}

fn enabled_levels() -> Vec<u16> {
    LEVELS
        .iter()
        .filter_map(|(feature_name, level)| feature(feature_name).then_some(*level))
        .collect()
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

/// Match the float ABI of 32-bit Arm firmware. Soft-float firmware may
/// start with the FPU disabled. Hard-float NuttX needs an explicit ABI
/// flag with GCC, even when cc selects the FPU with `-mfpu`.
fn arm_firmware_float_abi() -> Option<&'static str> {
    let arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
    let os = env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    if arch != "arm" || !matches!(os.as_str(), "none" | "nuttx") {
        return None;
    }
    match env::var("CARGO_CFG_TARGET_ABI").ok()?.as_str() {
        "eabi" => Some("-mfloat-abi=soft"),
        "eabihf" => Some("-mfloat-abi=hard"),
        _ => None,
    }
}

/// The AArch64 targets whose Rust target sets `+strict-align`: code for them
/// may run with the MMU off, where an unaligned access faults.
fn aarch64_strict_align() -> bool {
    let os = env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default() == "aarch64"
        && matches!(
            os.as_str(),
            "none" | "hermit" | "hyperlight" | "nuttx" | "qtee" | "teeos"
        )
}

/// The 32-bit Arm targets for kernels and firmware before Armv7 (v4T, v5TE,
/// v6, v6-M), v8-M Baseline, and v7-A. Their code may run with the MMU off
/// or alignment checks on, where an unaligned access faults, and most of
/// their Rust targets set `+strict-align` for that reason. The M-profile
/// mainline and R-profile targets, such as `thumbv7em-none-eabi`, allow
/// unaligned accesses.
fn arm_strict_align() -> bool {
    let target = env::var("TARGET").unwrap_or_default();
    let os = env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    let prefixes = [
        "armv4t",
        "armv5te",
        "armv6",
        "armv7a",
        "thumbv4t",
        "thumbv5te",
        "thumbv6",
        "thumbv7a",
        "thumbv8m.base",
    ];
    env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default() == "arm"
        && matches!(os.as_str(), "none" | "nuttx")
        && prefixes.iter().any(|prefix| target.starts_with(prefix))
}

/// Float ABI flags for built-in RISC-V targets that need an override.
/// Match the full target name because a custom target with the same ISA
/// can specify a different calling convention.
fn riscv_float_abi_flags() -> &'static [&'static str] {
    let target = env::var("TARGET").expect("missing target triple");
    match target.as_str() {
        // With -mabi=ilp32f alone, clang defaults to RV32GC, including D.
        "riscv32imafc-esp-espidf"
        | "riscv32imafc-unknown-none-elf"
        | "riscv32imafc-unknown-nuttx-elf" => &["-march=rv32imafc", "-mabi=ilp32f"],
        "riscv32imfc-unknown-none-elf" => &["-march=rv32imfc", "-mabi=ilp32f"],
        "riscv64gc-unknown-fuchsia"
        | "riscv64gc-unknown-hermit"
        | "riscv64gc-unknown-managarm-mlibc"
        | "riscv64gc-unknown-none-elf"
        | "riscv64gc-unknown-nuttx-elf"
        | "riscv64gc-unknown-openbsd"
        | "riscv64gc-unknown-redox" => &["-mabi=lp64d"],
        _ => &[],
    }
}

/// The targets for which GCC and clang implement `-fstack-clash-protection`.
/// Elsewhere, clang ignores the flag and warns that it is unused, which
/// fails builds with `-Werror`; cc's check of the flag hides that warning.
/// The flag would do little there anyway: bare-metal targets have no guard
/// page, and Apple's clang and MSVC probe large stack frames by default.
fn stack_clash_protection() -> bool {
    let arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
    let os = env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    matches!(os.as_str(), "linux" | "android" | "freebsd")
        && matches!(
            arch.as_str(),
            "x86" | "x86_64" | "aarch64" | "riscv32" | "riscv64" | "powerpc64" | "s390x"
        )
}

/// x86 and x86-64 targets for kernels and firmware, such as
/// `x86_64-unknown-none` and the UEFI targets, keep code off the SSE
/// registers and out of the red zone below the stack pointer. The C build
/// does neither, so these targets are not supported.
fn x86_bare_metal() -> bool {
    let arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
    let os = env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    matches!(arch.as_str(), "x86" | "x86_64") && matches!(os.as_str(), "none" | "uefi")
}

fn main() {
    let manifest_dir =
        PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").expect("missing manifest directory"));
    // `mlkem` is a symlink to `mlkem/` of the mlkem-native repository;
    // `cargo package` copies its contents into the packaged crate.
    let mlkem_dir = manifest_dir.join("mlkem");
    let config_dir = manifest_dir.join("c");

    println!("cargo:rerun-if-changed={}", config_dir.display());
    println!("cargo:rerun-if-changed=build.rs");
    check_cfg_options();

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

    let levels = enabled_levels();
    let operations = [
        "CARGO_FEATURE_KEYGEN",
        "CARGO_FEATURE_ENCAPSULATE",
        "CARGO_FEATURE_DECAPSULATE",
    ];
    assert!(
        !levels.is_empty() && operations.iter().any(|name| feature(name)),
        "mlkem-native needs a parameter set (feature mlkem512, mlkem768 or mlkem1024) \
         and an operation (feature keygen, encapsulate or decapsulate)"
    );

    assert!(
        !x86_bare_metal(),
        "mlkem-native-sys does not support x86 targets for kernels and firmware, \
         such as x86_64-unknown-none: the C would use the SSE registers and the red zone"
    );
    assert!(
        mlkem_dir.join("mlkem_native.c").is_file(),
        "mlkem-native source directory is missing mlkem_native.c: {}",
        mlkem_dir.display()
    );
    println!("cargo:rerun-if-changed={}", mlkem_dir.display());

    // The C is always built with the generated mlkem_native_rs_config.h;
    // only the Cargo features and `--cfg` options below change it.
    let mut build = cc::Build::new();
    build
        .include(&mlkem_dir)
        .include(&config_dir)
        .file(config_dir.join("mlkem_native_rs.c"))
        .define("MLK_CONFIG_FILE", Some("\"mlkem_native_rs_config.h\""))
        // cc adds -Wall -Wextra only while CFLAGS is unset; keep them when
        // CFLAGS is set, as in CI, which sets CFLAGS=-Werror. -Werror stays
        // out of build.rs: a warning that a newer C compiler adds would
        // otherwise break the builds of users, who cannot change the C.
        .warnings(true)
        .flag_if_supported("-std=c99");
    if stack_clash_protection() {
        // Probe each stack page of a large stack frame, so that a stack
        // overflow hits the guard page instead of jumping past it.
        build.flag_if_supported("-fstack-clash-protection");
    }
    if aarch64_without_neon() {
        // Keep the C compiler off the FP/SIMD registers as well. A compiler
        // without this flag must fail the build rather than emit SIMD code.
        build.flag("-mgeneral-regs-only");
    }
    if aarch64_strict_align() {
        // Align the C's accesses as the Rust target aligns its own. The
        // arrays Rust passes are only byte-aligned.
        build.flag("-mstrict-align");
    }
    if let Some(abi) = arm_firmware_float_abi() {
        build.flag(abi);
    }
    if arm_strict_align() {
        // GCC and clang allow unaligned accesses on Armv6 and v7-A unless
        // told otherwise.
        build.flag("-mno-unaligned-access");
    }
    build.flags(riscv_float_abi_flags());

    for level in &levels {
        let level_define = format!("RUST_BIND_CONFIG_MLKEM{level}");
        build.define(&level_define, None);
    }
    // Two or more parameter sets make a multilevel build, in which
    // mlkem-native appends the parameter set to the prefix. One parameter set
    // makes a plain build, as mlkem_native_config.h recommends, so the prefix
    // carries the parameter set. The symbols are the same either way.
    let c_prefix = if let [level] = levels[..] {
        format!("{prefix}{level}")
    } else {
        build.define("RUST_BIND_CONFIG_MULTILEVEL", None);
        prefix.clone()
    };
    if levels.len() == 2 {
        // The level that builds the shared code builds it for all three
        // levels, and the config makes internal functions static. With two
        // levels, some are never called: mlk_poly_cbd3 without ML-KEM-512,
        // the d5/d11 compression without ML-KEM-1024. The compiler drops
        // them; don't warn about them.
        let compiler = build.get_compiler();
        if compiler.is_like_msvc() && !compiler.is_like_clang_cl() {
            build.flag("/wd4505");
        } else {
            // GCC, clang, and clang-cl, which ignores /wd4505.
            build.flag("-Wno-unused-function");
        }
    }
    build.define("RUST_BIND_NAMESPACE_PREFIX", Some(c_prefix.as_str()));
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
    if feature("CARGO_CFG_MLKEM_NATIVE_NO_ASM") {
        build.define("RUST_BIND_CONFIG_NO_ASM", None);
    }

    build.compile(&library);
}
