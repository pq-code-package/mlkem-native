[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Examples

Each example is a small program with its own `Cargo.toml`, which selects the
features of `mlkem-native` that it shows.

| Example | Features |
| --- | --- |
| [`single_level`](single_level) | ML-KEM-1024 alone |
| [`multi_level`](multi_level) | All three parameter sets, as with the default features |
| [`encapsulate_only`](encapsulate_only) | Encapsulation alone, for a sender |
| [`decapsulate_only`](decapsulate_only) | Decapsulation alone, for a receiver |

Run one from `rust-bind/`:

```sh
cargo run -p example-multi-level
```

The examples that need coins take them from the operating system through the
`getrandom` crate. `encapsulate_only` and `decapsulate_only` cannot generate
keys, so they import a public key, or a secret key and a ciphertext, from the
C test vectors. A real program receives these from its peer or reads them
from storage.
