[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Rust bindings

Rust bindings for mlkem-native, as two crates:

- `mlkem-native-sys` builds mlkem-native from the C sources of the
  mlkem-native repository and declares its C API.
- [`mlkem-native`](mlkem-native/README.md) provides a safe wrapper around
  `mlkem-native-sys`.

The crates build the portable C code. [`rust/`](../rust) contains a separate
implementation of ML-KEM in Rust with the same API.

## Example

```toml
[dependencies]
mlkem-native = "0.1"
getrandom = "0.4"
zeroize = "1"
```

```rust
use mlkem_native::mlkem768;
use zeroize::Zeroizing;

fn main() -> Result<(), mlkem_native::Error> {
    // The receiver generates a key pair.
    let mut coins = Zeroizing::new([0; mlkem768::KEYPAIR_COINS_BYTES]);
    getrandom::fill(&mut *coins).expect("no random numbers");

    let mut public_key = mlkem768::PublicKey::uninit();
    let mut secret_key = mlkem768::SecretKey::uninit();
    mlkem768::keypair_derand(&coins, &mut public_key, &mut secret_key)?;

    // The sender encapsulates to the receiver's public key.
    let mut coins = Zeroizing::new([0; mlkem768::ENCAPSULATION_COINS_BYTES]);
    getrandom::fill(&mut *coins).expect("no random numbers");

    let mut ciphertext = mlkem768::Ciphertext::uninit();
    let mut sender_secret = mlkem768::SharedSecret::uninit();
    mlkem768::encapsulate_derand(&public_key, &coins, &mut ciphertext, &mut sender_secret)?;

    // The receiver decapsulates the ciphertext.
    let mut receiver_secret = mlkem768::SharedSecret::uninit();
    mlkem768::decapsulate(&secret_key, &ciphertext, &mut receiver_secret)?;
    assert_eq!(sender_secret.as_bytes(), receiver_secret.as_bytes());
    Ok(())
}
```

See [`examples/`](examples/README.md) for example applications, and the
[`mlkem-native` README](mlkem-native/README.md) for the full API and the
configuration.

## Features

- ML-KEM-512, ML-KEM-768 and ML-KEM-1024, one module each, with typed
  public keys, secret keys, ciphertexts and shared secrets.
- `no_std`, no heap allocation, and no `unsafe` in the public API.
- The FIPS 203 input checks of public and secret keys, on request and in
  every encapsulation and decapsulation.
- Secret keys and shared secrets are zeroized when dropped. The operations
  write into values that the caller owns, so the crate moves no secret;
  [`examples/kem_trait`](examples/kem_trait) builds an API that returns
  values on top of them.
- Cargo features select the parameter sets and operations to build, for
  example ML-KEM-768 encapsulation alone.

## Limitations

- Key generation and encapsulation take their random coins from the caller;
  the crates contain no random number generator.
- Key generation runs no pairwise consistency test (PCT).
- Portable C only: mlkem-native's native backends (assembly for x86-64,
  AArch64 and others) are not built yet.
- The C configuration is fixed: no custom allocator, FIPS-202 or backend.
- Zeroization is best effort: the compiler may leave copies of secrets on
  the stack.

## Development

From `rust-bind/`:

```text
cargo fmt --all -- --check
nix develop ..#rust --command scripts/tests all
nix develop ..#cross-aarch64-embedded --command cargo run --release -p baremetal-mlkem --target aarch64-unknown-none-softfloat
nix develop ..#rust --command cargo clippy --locked --workspace --all-targets --all-features -- -D warnings
nix develop ..#rust --command cargo package --locked -p mlkem-native-sys -p mlkem-native
```

`scripts/tests all` runs the tests with the default features, including the
KAT check against `META.yml` and the ACVP and Wycheproof test vectors. It
needs Cargo and Python: the `rust` nix shell has both, or use rustup and
Python outside nix. Avoid rustup's Rust in the `default` nix shell on macOS,
where the test binaries abort on the first panic instead of reporting it.
`--features` and `--cfg` select another
configuration; [`scripts/`](scripts/README.md) describes them. CI runs
these commands in
[`.github/workflows/rust-bind.yml`](../.github/workflows/rust-bind.yml) of
the mlkem-native repository, with the minimum supported Rust version
(`rust-version` in `Cargo.toml`) and a recent stable Rust, pinned in the
workflow:

- `scripts/tests all` with the default features on x86-64 and AArch64
  Linux and on macOS;
- `scripts/tests func` and `kat` with the default features on Windows
  (MSVC);
- the bare-metal test below.

With the minimum supported version on x86-64 Linux, it also tests each
parameter set alone, two parameter sets, each operation alone, and each
`--cfg` option. CI also builds the documentation as docs.rs
does, with a nightly Rust pinned in the workflow.

[`test/baremetal/`](test/baremetal) checks the test vectors of the
mlkem-native C tests on the bare-metal QEMU `virt` machine, built for
`aarch64-unknown-none-softfloat` with FP and SIMD turned off, so that any FP
or SIMD instruction traps. It uses the startup code, semihosting and linker
script of the C bare-metal tests, in `test/baremetal/platform/aarch64-virt/`
of the mlkem-native repository, through the symlink
`test/baremetal/platform`, and `.cargo/config.toml` runs it in QEMU. It needs the `aarch64-unknown-none-softfloat` target of rustup, and
QEMU and the bare-metal GCC of the `cross-aarch64-embedded` nix shell.

`scripts/autogen` of the mlkem-native repository generates
`mlkem-native/tests/data/test_vectors.rs` from the test vectors of the C
tests, `test/test_vectors/expected_test_vectors_multilevel.h` there.

## Publishing

Both crates have the version in `Cargo.toml`'s `workspace.package`. A
release bumps it, together with the exact `version` of the
`mlkem-native-sys` dependency in `mlkem-native/Cargo.toml`, and runs
`cargo update --workspace` to update `Cargo.lock`. A release that changes
the semver-compatible part of the version, such as 0.1 to 0.2, also changes
the `links` key in `mlkem-native-sys/Cargo.toml`, and with it the symbol
names; `build.rs` fails if `links` does not match the version. From a clean
checkout of the release commit:

```text
nix develop ..#rust --command cargo publish --locked -p mlkem-native-sys -p mlkem-native
```

Packaging or publishing both crates in one command needs Cargo 1.90 or
later, newer than the minimum supported Rust version 1.85; the `rust` nix
shell provides one.

This publishes `mlkem-native-sys` first, then `mlkem-native`. `cargo package`
copies the files behind the `mlkem` symlink, so the published sys crate
contains the C sources of that commit, and `.cargo_vcs_info.json` in each
crate records the commit. CI runs `cargo package` for both crates, which
builds them from the files crates.io would get.
