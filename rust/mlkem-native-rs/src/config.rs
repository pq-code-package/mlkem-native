// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// WARNING: This file is auto-generated from scripts/autogen
//          in the mlkem-native repository.
//          Do not modify it directly.

//! The configuration of this build, from the Cargo features and `--cfg`
//! options. Each constant has the name of the matching C option in
//! `mlkem_native_config.h`, without the prefix that all of them share.
//! `test/configs/options.yml` lists all options.

#[cfg(not(any(feature = "mlkem512", feature = "mlkem768", feature = "mlkem1024")))]
compile_error!("needs a feature out of mlkem512, mlkem768, mlkem1024");

#[cfg(not(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate")))]
compile_error!("needs a feature out of keygen, encapsulate, decapsulate");

/// The parameter sets in the build.
///
/// Cargo features `mlkem512`, `mlkem768`, `mlkem1024`.
pub const PARAMETER_SETS: &[u16] = &[
    #[cfg(feature = "mlkem512")]
    512,
    #[cfg(feature = "mlkem768")]
    768,
    #[cfg(feature = "mlkem1024")]
    1024,
];

/// Leave out key generation and the code only it needs.
///
/// Set unless the Cargo feature `keygen` is on.
pub const NO_KEYPAIR_API: bool = cfg!(not(feature = "keygen"));

/// Leave out encapsulation, `check_pk` and the code only they need.
///
/// Set unless the Cargo feature `encapsulate` is on.
pub const NO_ENCAPS_API: bool = cfg!(not(feature = "encapsulate"));

/// Leave out decapsulation, `check_sk` and the code only they need.
///
/// Set unless the Cargo feature `decapsulate` is on.
pub const NO_DECAPS_API: bool = cfg!(not(feature = "decapsulate"));

/// Leave out the functions that draw their own randomness, from an external
/// `randombytes`, and keep only the deterministic ones.
///
/// Set unless the Cargo feature `randomized` is on.
pub const NO_RANDOMIZED_API: bool = cfg!(not(feature = "randomized"));

/// Run the Pairwise Consistency Test of FIPS 140-3 on every generated key
/// pair. This makes key generation much slower.
///
/// Set with the Cargo feature `pct`.
pub const KEYGEN_PCT: bool = cfg!(feature = "pct");

/// Use the assembly for the arithmetic, if the target has any.
///
/// Set with the Cargo feature `native_backend_arith`.
/// `MLK_CONFIG_NO_ASM` wins over it.
pub const USE_NATIVE_BACKEND_ARITH: bool = cfg!(all(feature = "native_backend_arith", not(mlkem_native_no_asm)));

/// Use the assembly for Keccak-f1600, if the target has any.
///
/// Set with the Cargo feature `native_backend_fips202`.
/// `MLK_CONFIG_NO_ASM` wins over it.
pub const USE_NATIVE_BACKEND_FIPS202: bool = cfg!(all(feature = "native_backend_fips202", not(mlkem_native_no_asm)));

/// Use neither the assembly backends nor inline assembly. Value barriers
/// and zeroization then use volatile accesses.
///
/// Set with `--cfg mlkem_native_no_asm`.
pub const NO_ASM: bool = cfg!(mlkem_native_no_asm);

/// Use a volatile read instead of inline assembly for value barriers.
///
/// Set with `--cfg mlkem_native_no_asm_value_barrier`.
pub const NO_ASM_VALUE_BARRIER: bool = cfg!(mlkem_native_no_asm_value_barrier);

/// Run one Keccak computation at a time, for hardware accelerators that
/// hold a single state.
///
/// Set with `--cfg mlkem_native_serial_fips202`.
pub const SERIAL_FIPS202_ONLY: bool = cfg!(mlkem_native_serial_fips202);

/// Zeroize with `mlkem_native_zeroize(ptr: *mut u8, len: usize)`, which the
/// program defines.
///
/// Set with `--cfg mlkem_native_custom_zeroize`.
pub const CUSTOM_ZEROIZE: bool = cfg!(mlkem_native_custom_zeroize);

/// Ask `mlkem_native_check_capability(cap: SysCap) -> bool`, which the
/// program defines, whether the CPU has a feature that the assembly needs.
/// Otherwise, the target features of the build decide.
///
/// Set with `--cfg mlkem_native_custom_capability`.
pub const CUSTOM_CAPABILITY_FUNC: bool = cfg!(mlkem_native_custom_capability);

/// All options by C name, for comparison with a C build.
pub const C_OPTIONS: &[(&str, bool)] = &[
    ("MLK_CONFIG_NO_KEYPAIR_API", NO_KEYPAIR_API),
    ("MLK_CONFIG_NO_ENCAPS_API", NO_ENCAPS_API),
    ("MLK_CONFIG_NO_DECAPS_API", NO_DECAPS_API),
    ("MLK_CONFIG_NO_RANDOMIZED_API", NO_RANDOMIZED_API),
    ("MLK_CONFIG_KEYGEN_PCT", KEYGEN_PCT),
    ("MLK_CONFIG_USE_NATIVE_BACKEND_ARITH", USE_NATIVE_BACKEND_ARITH),
    ("MLK_CONFIG_USE_NATIVE_BACKEND_FIPS202", USE_NATIVE_BACKEND_FIPS202),
    ("MLK_CONFIG_NO_ASM", NO_ASM),
    ("MLK_CONFIG_NO_ASM_VALUE_BARRIER", NO_ASM_VALUE_BARRIER),
    ("MLK_CONFIG_SERIAL_FIPS202_ONLY", SERIAL_FIPS202_ONLY),
    ("MLK_CONFIG_CUSTOM_ZEROIZE", CUSTOM_ZEROIZE),
    ("MLK_CONFIG_CUSTOM_CAPABILITY_FUNC", CUSTOM_CAPABILITY_FUNC),
];
