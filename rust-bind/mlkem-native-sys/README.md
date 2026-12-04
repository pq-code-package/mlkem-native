[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# mlkem-native-sys

Builds [mlkem-native](https://github.com/pq-code-package/mlkem-native) from
source and declares its derandomized C API for Rust. The crate contains the
C sources it builds. `src/lib.rs` is generated from `mlkem/mlkem_native.h`.

Most applications should use the safe
[`mlkem-native`](https://crates.io/crates/mlkem-native) crate, whose README
lists the features and how to choose them.

## The C build

`build.rs` compiles mlkem-native with the configuration in
`c/mlkem_native_rs_config.h`, which autogen generates. The Cargo features,
two `--cfg` options and the Rust target change it:

- The parameter-set features select the levels to build. The build is
  always a multilevel build of mlkem-native, so code shared by the levels is
  built once.
- The operation features leave out the C API functions that are not needed.
  Without any operation, nothing is built.
- With `native`, the backend follows the target and its features, as set by
  `--target`, `-C target-feature` or `-C target-cpu`. The x86-64 backend
  needs `avx2`, `bmi2` and `popcnt`; AVX-512 code is added when `avx512f`,
  `avx512vl` and `avx512dq` are also enabled. The backend is fixed at build
  time, and the C code assumes the CPU it runs on has the selected features.
- AArch64 targets without `neon`, such as `aarch64-unknown-none-softfloat`,
  get portable C compiled with `-mgeneral-regs-only`.
- `--cfg mlkem_native_no_asm` builds without native code or inline
  assembly and uses a C zeroization loop.
- `--cfg mlkem_native_serial_fips202` sets `MLK_CONFIG_SERIAL_FIPS202_ONLY`.

The `--cfg` options come from `RUSTFLAGS` or `.cargo/config.toml`, so only
the final build sets them, not a dependency.

As in other `-sys` crates built with the `cc` crate, the C compiler and its
flags also follow `CC`, `CFLAGS`, `CFLAGS_<target>` and related environment
variables. Flags such as `-mavx2` therefore change the C build as well. The
build fails if such flags replace `MLK_CONFIG_FILE` or set
`MLK_CONFIG_CONTEXT_PARAMETER`, which would add a parameter to every C
function that the Rust declarations do not pass.

The library and its symbols carry the semver-compatible part of the crate
version, for example `mlkem_native_rs_0_1_mlkem768_keypair_derand` for every
0.1.x release, and so does the `links` key. Two incompatible releases can
therefore be linked into one program; Cargo never links two compatible ones.

## License

Apache-2.0 OR ISC OR MIT.
