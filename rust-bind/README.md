[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Rust bindings

This directory holds the Rust bindings for mlkem-native, as two crates:

- [`mlkem-native`](mlkem-native/README.md) is the safe API. Its README is the
  user documentation, also shown on crates.io and docs.rs.
- `mlkem-native-sys` builds the C and declares the raw FFI.

[`examples/`](examples/README.md) holds one example program per
configuration, [`verification/`](verification/README.md) the Verus proof of
the calls into C, and [`scripts/`](scripts/README.md) the test and
verification scripts.

## Development

From `rust-bind/`:

```text
cargo test --locked --all-features --all-targets
scripts/check-configs
scripts/verify-verus
nix develop ..#rust --command cargo clippy --locked --workspace --all-targets --all-features -- -D warnings
nix develop ..#rust --command cargo package --locked -p mlkem-native-sys -p mlkem-native
```

CI runs these, and `scripts/check-native` for the native backends, in
`.github/workflows/rust-bind.yml`.

The repository's `autogen` generates the test vectors in
`mlkem-native/tests/data/test_vectors.rs` from the C test vectors.

## Publishing

Both crates have the version in `Cargo.toml`'s `workspace.package`. A
release bumps it, and the `version` of the `mlkem-native-sys` dependency in
`mlkem-native/Cargo.toml` with it. From a clean checkout of the release
commit:

```text
cargo publish --locked -p mlkem-native-sys -p mlkem-native
```

This publishes `mlkem-native-sys` first, then `mlkem-native`. `cargo package`
copies the files behind the `mlkem` symlink, so the published sys crate
contains the C sources of that commit, and `.cargo_vcs_info.json` in each
crate records the commit. CI runs `cargo package` for both crates, which
builds them from the files crates.io would get.
