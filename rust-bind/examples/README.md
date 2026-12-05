[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Examples

Each example is a small program with its own `Cargo.toml`, which selects the
features of `mlkem-native` that it shows. Each checks its results against the
C test vectors.

| Example | Features |
| --- | --- |
| [`basic`](basic) | The defaults: ML-KEM-1024 and all operations |
| [`single_level`](single_level) | ML-KEM-768 alone |
| [`multi_level`](multi_level) | All three parameter sets in one program |
| [`encapsulate_only`](encapsulate_only) | Encapsulation alone, for a sender |
| [`decapsulate_only`](decapsulate_only) | Decapsulation alone, for a receiver |
| [`native`](native) | The defaults plus the assembly backend |
| [`no_asm`](no_asm) | The defaults in portable C without assembly |
| [`serial_fips202`](serial_fips202) | The defaults with one Keccak computation at a time |

Run one from `rust-bind/`:

```sh
cargo run -p example-basic
```

The examples take their coins from the test vectors. A real application
draws them from a cryptographically secure random number generator.
