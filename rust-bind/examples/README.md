[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Examples

Small programs that show how an application uses the `mlkem-native` crate.

| Example | Features |
| --- | --- |
| [`single_level`](single_level) | ML-KEM-1024 alone |
| [`multi_level`](multi_level) | All three parameter sets, as with the default features |
| [`encapsulate_only`](encapsulate_only) | Encapsulation alone, for a sender |
| [`decapsulate_only`](decapsulate_only) | Decapsulation alone, for a receiver |
| [`kem_trait`](kem_trait) | ML-KEM-768 behind the `Kem` trait of the [`kem`](https://crates.io/crates/kem) crate, an API that returns its results |

Run one from `rust-bind/`:

```sh
cargo run -p example-multi-level
```

`kem_trait` is its own workspace, so that the `kem` crate and its
dependencies stay out of `Cargo.lock` of the bindings, and needs its
manifest instead:

```sh
cargo run --manifest-path examples/kem_trait/Cargo.toml
```

`scripts/tests examples -l <name>` runs any of them by directory name.

The examples that need coins take them from the operating system through the
`getrandom` crate. `encapsulate_only` and `decapsulate_only` cannot generate
keys, so they import a public key, or a secret key and a ciphertext, from the
test vectors of the mlkem-native C tests. A real program receives these from
its peer or reads them from storage.
