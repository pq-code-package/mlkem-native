[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# mlkem-native-sys

Builds [mlkem-native](https://github.com/pq-code-package/mlkem-native) from
source and declares its derandomized C API for Rust. The crate contains the
C sources it builds, in `mlkem/`, which is `mlkem/` of the mlkem-native
repository. `scripts/autogen` of the mlkem-native repository generates
`src/lib.rs` from the C header `mlkem/mlkem_native.h`.

Most applications should use the safe
[`mlkem-native`](https://crates.io/crates/mlkem-native) crate, whose README
lists the features and how to choose them.

## Configuration

| Setting | Effect |
| --- | --- |
| Features `mlkem512`, `mlkem768`, `mlkem1024` | Parameter sets to build (default: all three) |
| Features `keygen`, `encapsulate`, `decapsulate` | Operations to build (default: all three) |
| `--cfg mlkem_native_no_asm` | No inline assembly in the C code |
| `--cfg mlkem_native_serial_fips202` | Sets `MLK_CONFIG_SERIAL_FIPS202_ONLY` |

The build fails without at least one parameter set and one operation. The
`--cfg` options come from `RUSTFLAGS` or `.cargo/config.toml`, so only the
final build sets them. Any other `--cfg mlkem_native_*` option fails the
build. The C compiler and its flags follow `CC`, `CFLAGS` and the other
environment variables of the `cc` crate.

## Build details

`build.rs` compiles mlkem-native's portable C, without its native backends,
with the configuration `c/mlkem_native_rs_config.h`, which `scripts/autogen`
generates. It matches the C flags to the Rust target:

- AArch64 targets without `neon`: `-mgeneral-regs-only`.
- 32-bit Arm firmware targets with the soft-float ABI (`eabi`):
  `-mfloat-abi=soft`.
- Targets that set `+strict-align`: `-mstrict-align` on AArch64,
  `-mno-unaligned-access` on 32-bit Arm.
- x86 targets for kernels and firmware, such as `x86_64-unknown-none`: not
  supported; the build fails.

The symbols carry the semver-compatible part of the crate version, for
example `mlkem_native_rs_0_1_mlkem768_keypair_derand`, so two incompatible
releases can be linked into one program.

## License

Apache-2.0 OR ISC OR MIT.
