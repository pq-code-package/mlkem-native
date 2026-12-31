// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Selects the native backends and prepares the assembly of `mlkem/src/`,
//! which the C code uses as well, for `global_asm!`. This needs no C
//! toolchain: rustc assembles the code.

use std::path::{Path, PathBuf};
use std::{env, fs};

fn cfg(name: &str) -> bool {
    env::var_os(format!("CARGO_CFG_{}", name.to_uppercase())).is_some()
}

fn cfg_value(name: &str) -> String {
    env::var(format!("CARGO_CFG_{}", name.to_uppercase())).unwrap_or_default()
}

fn cargo_feature(name: &str) -> bool {
    env::var_os(format!("CARGO_FEATURE_{}", name.to_uppercase())).is_some()
}

/// The backend macros of `mlkem/src/sys.h`, `mlkem/src/native/meta.h` and
/// `mlkem/src/fips202/native/*/auto.h`, as `--cfg` options with the same names
/// in lower case, and whether each is set. Only `mlk_fips202_backend_*`, which
/// select the module with the functions, have no counterpart in C.
fn backends() -> Vec<(&'static str, bool)> {
    let arch = cfg_value("target_arch");
    let features = cfg_value("target_feature");
    let feature = |name| features.split(',').any(|f| f == name);
    let asm = !cfg("mlkem_native_no_asm");
    let arith = cargo_feature("native_backend_arith");
    let fips202 = cargo_feature("native_backend_fips202");
    // With this option, assembly beyond the target features gets built as well,
    // and src/capability.rs asks the CPU before each use.
    let detect = cfg("mlkem_native_runtime_cpu_detect");

    let x86_64 = asm && arch == "x86_64";
    let avx2 = x86_64 && (detect || feature("avx2"));
    let avx512 = x86_64 && (detect || ["avx512f", "avx512vl", "avx512dq"].into_iter().all(feature));

    let aarch64 = asm && arch == "aarch64" && cfg_value("target_endian") == "little";
    let neon = aarch64 && feature("neon");
    let sha3 = neon && feature("sha3");
    let fast_sha3 = cfg_value("target_vendor") == "apple" || cfg("mlkem_native_aarch64_fast_sha3");
    let slow_shifter = cfg("mlkem_native_aarch64_slow_barrel_shifter");

    vec![
        ("mlk_arith_backend_x86_64_default", arith && avx2),
        ("mlk_arith_backend_aarch64", arith && neon),
        ("mlk_fips202_backend_x86_64", fips202 && avx2),
        ("mlk_fips202_backend_aarch64", fips202 && aarch64),
        ("mlk_fips202_x86_64_need_x1_avx512", fips202 && avx512),
        ("mlk_fips202_x86_64_need_x4_avx512", fips202 && avx512),
        (
            "mlk_fips202_x86_64_need_x4_avx2",
            fips202 && avx2 && (detect || !avx512),
        ),
        (
            "mlk_fips202_aarch64_need_x1_v84a",
            fips202 && sha3 && fast_sha3,
        ),
        (
            "mlk_fips202_aarch64_need_x1_scalar",
            fips202 && aarch64 && !(sha3 && fast_sha3) && !slow_shifter,
        ),
        (
            "mlk_fips202_aarch64_need_x2_v84a",
            fips202 && sha3 && fast_sha3,
        ),
        (
            "mlk_fips202_aarch64_need_x4_v8a_v84a_scalar_hybrid",
            fips202 && sha3 && !fast_sha3,
        ),
        (
            "mlk_fips202_aarch64_need_x4_v8a_scalar_hybrid",
            fips202 && neon && !sha3,
        ),
    ]
}

/// Copies the instructions of an assembly file, without the C preprocessor
/// directives and symbol macros around them, to `OUT_DIR/<function>.s`.
/// `asm_fn!` in src/native/asm.rs adds the symbol.
///
/// The labels get the version of the crate, as the symbol does: LTO puts all
/// `global_asm!` of a program into one unit, where the labels of two
/// incompatible releases would clash.
fn extract_asm(file: &Path, out_dir: &Path) {
    let text = fs::read_to_string(file).unwrap();
    let parts = text
        .split_once("\nMLK_ASM_FN_SYMBOL(")
        .and_then(|(_, rest)| rest.split_once(")\n"))
        .and_then(|(name, rest)| {
            let (code, _) = rest.split_once(&format!("\nMLK_ASM_FN_SIZE({name})\n"))?;
            Some((name, code))
        });
    let Some((name, code)) = parts else {
        panic!("{}: cannot find the assembly function", file.display());
    };
    assert!(
        !code.contains("\n#") && !code.contains("MLK_"),
        "{}: {name} needs the C preprocessor",
        file.display()
    );
    let version = |part| env::var(format!("CARGO_PKG_VERSION_{part}")).unwrap();
    let label_prefix = format!("Lmlk_{}_{}_", version("MAJOR"), version("MINOR"));
    let code = code.replace("Lmlk_", &label_prefix);
    fs::write(out_dir.join(format!("{name}.s")), code).unwrap();
}

/// Fails the build for a `--cfg mlkem_native_*` option that Cargo.toml does
/// not list. The compiler checks only the names that the source uses, so a
/// misspelt option on the command line would silently build the default.
fn check_cfgs() {
    println!("cargo:rerun-if-changed=Cargo.toml");
    let manifest = include_str!("Cargo.toml");
    for (name, _) in env::vars_os() {
        let Some(cfg) = name.to_str().and_then(|n| n.strip_prefix("CARGO_CFG_")) else {
            continue;
        };
        let cfg = cfg.to_lowercase();
        assert!(
            !cfg.starts_with("mlkem_native_") || manifest.contains(&format!("cfg({cfg})")),
            "unknown --cfg {cfg}: see check-cfg in Cargo.toml of mlkem-native-rs"
        );
    }
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    check_cfgs();

    let mut native = false;
    for (name, enabled) in backends() {
        println!("cargo:rustc-check-cfg=cfg({name})");
        if enabled {
            println!("cargo:rustc-cfg={name}");
            native = true;
        }
    }
    if !native {
        return;
    }

    // `mlkem` is a symlink to `mlkem/` of the mlkem-native repository;
    // `cargo package` copies its contents into the packaged crate.
    let arch = cfg_value("target_arch");
    let out_dir = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    for dir in ["mlkem/src/native", "mlkem/src/fips202/native"] {
        let dir = Path::new(dir).join(&arch).join("src");
        println!("cargo:rerun-if-changed={}", dir.display());
        for entry in fs::read_dir(&dir).unwrap() {
            let file = entry.unwrap().path();
            if file.extension().is_some_and(|e| e == "S") {
                extract_asm(&file, &out_dir);
            }
        }
    }
}
