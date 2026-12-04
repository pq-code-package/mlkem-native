[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Rust bindings

Rust bindings for mlkem-native, as two crates:

- `mlkem-native-sys` builds mlkem-native from the C sources in this
  repository and declares its C API.
- [`mlkem-native`](mlkem-native/README.md) provides a safe wrapper around
  `mlkem-native-sys`.

## Example

```toml
[dependencies]
mlkem-native = "0.1"
getrandom = "0.3"
```

```rust
use mlkem_native::{mlkem768, Error};

fn main() -> Result<(), Error> {
    let mut keypair_coins = [0; mlkem768::KEYPAIR_COINS_BYTES];
    getrandom::fill(&mut keypair_coins).expect("no random numbers");
    let (public_key, secret_key) = mlkem768::keypair_derand(&keypair_coins)?;

    let mut encapsulation_coins = [0; mlkem768::ENCAPSULATION_COINS_BYTES];
    getrandom::fill(&mut encapsulation_coins).expect("no random numbers");
    let (ciphertext, sender_secret) =
        mlkem768::encapsulate_derand(&public_key, &encapsulation_coins)?;

    let receiver_secret = mlkem768::decapsulate(&secret_key, &ciphertext)?;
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
- Secret keys and shared secrets are zeroized when dropped.
- Cargo features select the parameter sets and operations to build, for
  example ML-KEM-768 encapsulation alone.
- With the `native` feature, mlkem-native's native backends for the target
  CPU, such as AVX2 on x86-64 and Neon on AArch64.

## Limitations

- Key generation and encapsulation take their random coins from the caller;
  the crates contain no random number generator.
- Key generation runs no pairwise consistency test (PCT).
- The C configuration is fixed: no custom allocator, FIPS-202 or backend.
- The native backend is chosen at build time from the target features;
  there is no detection of CPU features at run time.
- Zeroization is best effort: the compiler may leave copies of secrets on
  the stack.

## Development

From `rust-bind/`:

```text
cargo fmt --all -- --check
cargo test --locked --all-features --all-targets
cargo test --locked --doc
scripts/check-configs
nix develop ..#rust --command cargo clippy --locked --workspace --all-targets --all-features -- -D warnings
nix develop ..#rust --command cargo package --locked -p mlkem-native-sys -p mlkem-native
```

[`scripts/`](scripts/README.md) describes the test scripts. CI runs these in
`.github/workflows/rust-bind.yml`, together with `scripts/check-native` for
the native backends, the tests on Windows (MSVC), a bare-metal `no_std` build
for `aarch64-unknown-none-softfloat`, and the documentation build of docs.rs
with nightly Rust.

The repository's `autogen` generates the test vectors in
`mlkem-native/tests/data/test_vectors.rs` from the C test vectors.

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
cargo publish --locked -p mlkem-native-sys -p mlkem-native
```

This publishes `mlkem-native-sys` first, then `mlkem-native`. `cargo package`
copies the files behind the `mlkem` symlink, so the published sys crate
contains the C sources of that commit, and `.cargo_vcs_info.json` in each
crate records the commit. CI runs `cargo package` for both crates, which
builds them from the files crates.io would get.
