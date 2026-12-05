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
`c/mlkem_native_rs_config.h`, which autogen generates. Only the Cargo
features and the Rust target change it:

- The parameter-set features select the levels to build. With more than one,
  code shared by the levels is built once.
- The operation features leave out the C API functions that are not needed.
  Without any operation, nothing is built.
- With `native`, the backend follows the target and its features, as set by
  `--target`, `-C target-feature` or `-C target-cpu`. The x86-64 backend
  needs `avx2`, `bmi2` and `popcnt`; AVX-512 code is added when `avx512f`,
  `avx512vl` and `avx512dq` are also enabled. The backend is fixed at build
  time, and the C code assumes the CPU it runs on has the selected features.
- AArch64 targets without `neon`, such as `aarch64-unknown-none-softfloat`,
  get portable C compiled with `-mgeneral-regs-only`.
- `no-asm` builds without native code or inline assembly and uses a C
  zeroization loop.
- `serial-fips202` sets `MLK_CONFIG_SERIAL_FIPS202_ONLY`.

As in other `-sys` crates built with the `cc` crate, the C compiler and its
flags also follow `CC`, `CFLAGS`, `CFLAGS_<target>` and related environment
variables. Flags such as `-mavx2` therefore change the C build as well.

## License

Apache-2.0 OR ISC OR MIT.
