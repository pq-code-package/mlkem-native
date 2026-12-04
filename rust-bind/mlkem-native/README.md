[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# mlkem-native

Safe, `no_std`, allocation-free Rust bindings for
[mlkem-native](https://github.com/pq-code-package/mlkem-native), a C
implementation of ML-KEM (FIPS 203).

The crate builds mlkem-native from source through
[`mlkem-native-sys`](https://crates.io/crates/mlkem-native-sys), so it needs
a C compiler. All functions take their randomness from the caller. A
randomized API and the Pairwise Consistency Test (PCT) are presently out of
scope.

## Use

```rust
use mlkem_native::{mlkem1024, Error};

// Both coin arrays must come from a cryptographically secure random number
// generator, fresh for each call.
fn round_trip(
    keypair_coins: &[u8; mlkem1024::KEYPAIR_COINS_BYTES],
    encapsulation_coins: &[u8; mlkem1024::ENCAPSULATION_COINS_BYTES],
) -> Result<(), Error> {
    let (public_key, secret_key) = mlkem1024::keypair_derand(keypair_coins)?;
    let (ciphertext, sender_secret) = mlkem1024::enc_derand(&public_key, encapsulation_coins)?;
    let receiver_secret = mlkem1024::dec(&ciphertext, &secret_key)?;
    assert_eq!(sender_secret.as_bytes(), receiver_secret.as_bytes());
    Ok(())
}
```

The minimum supported Rust version is 1.81.

## API

```text
mlkem_native
├── Error
└── mlkem512, mlkem768, mlkem1024    one module per enabled parameter set
    ├── keypair_derand(&coins)         -> (PublicKey, SecretKey)
    ├── enc_derand(&PublicKey, &coins) -> (Ciphertext, SharedSecret)
    ├── dec(&Ciphertext, &SecretKey)   -> SharedSecret
    ├── check_pk(&[u8; PUBLIC_KEY_BYTES])
    ├── check_sk(&[u8; SECRET_KEY_BYTES])
    ├── PublicKey, SecretKey, Ciphertext, SharedSecret
    └── PUBLIC_KEY_BYTES, SECRET_KEY_BYTES, CIPHERTEXT_BYTES,
        SHARED_SECRET_BYTES, KEYPAIR_COINS_BYTES, ENCAPSULATION_COINS_BYTES
```

Every function returns `Result<_, Error>`. `keypair_derand` needs the
`keygen` feature, `enc_derand` and `check_pk` need `encapsulate`, and `dec`
and `check_sk` need `decapsulate`.

| Type | Returned by | Imported with | Zeroized on drop | `Clone` |
| --- | --- | --- | --- | --- |
| `PublicKey` | `keypair_derand` | `PublicKey::from_bytes`, which validates the key | no | yes |
| `SecretKey` | `keypair_derand` | `SecretKey::from_bytes`, which validates the key | yes | no |
| `Ciphertext` | `enc_derand` | `Ciphertext::from_bytes`, which accepts every encoding | yes | no |
| `SharedSecret` | `enc_derand`, `dec` | | yes | no |

`as_bytes` returns the encoding of each value. `Ciphertext::from_bytes`
needs no validation because ML-KEM uses implicit rejection: for a malformed
ciphertext, `dec` returns an unrelated shared secret instead of an error.

## Configuration

Cargo features select what the crate builds. The defaults are ML-KEM-1024
with all operations:

```toml
[dependencies]
mlkem-native = "0.1"
```

| Feature | Selects | Example |
| --- | --- | --- |
| `mlkem512`, `mlkem768`, `mlkem1024` | Parameter sets, in any combination | [`single_level`](https://github.com/pq-code-package/mlkem-native/tree/main/rust-bind/examples/single_level), [`multi_level`](https://github.com/pq-code-package/mlkem-native/tree/main/rust-bind/examples/multi_level) |
| `keygen`, `encapsulate`, `decapsulate` | Operations, in any combination | [`encapsulate_only`](https://github.com/pq-code-package/mlkem-native/tree/main/rust-bind/examples/encapsulate_only), [`decapsulate_only`](https://github.com/pq-code-package/mlkem-native/tree/main/rust-bind/examples/decapsulate_only) |
| `native` | Assembly for the target CPU, where available | [`native`](https://github.com/pq-code-package/mlkem-native/tree/main/rust-bind/examples/native) |
| `no-asm` | Portable C without any assembly; overrides `native` | [`no_asm`](https://github.com/pq-code-package/mlkem-native/tree/main/rust-bind/examples/no_asm) |
| `serial-fips202` | One Keccak computation at a time instead of four in parallel; slower | [`serial_fips202`](https://github.com/pq-code-package/mlkem-native/tree/main/rust-bind/examples/serial_fips202) |

To choose, turn off the defaults and list what you need. For example, a
sender that only encapsulates with ML-KEM-768:

```toml
[dependencies]
mlkem-native = { version = "0.1", default-features = false, features = ["mlkem768", "encapsulate"] }
```

For assembly, enable `native` and build for the CPU the program runs on:

```toml
[dependencies]
mlkem-native = { version = "0.1", features = ["native"] }
```

```sh
RUSTFLAGS="-C target-cpu=native" cargo build --release
```

On x86-64, the assembly needs `avx2`, `bmi2` and `popcnt`; without them, the
build uses portable C. AArch64 needs no flags. A program built for CPU
features does not run on CPUs without them.

The C compiler and its flags follow `CC` and `CFLAGS`, as in other crates
that build C. The
[`mlkem-native-sys` README](https://github.com/pq-code-package/mlkem-native/blob/main/rust-bind/mlkem-native-sys/README.md)
describes how the features configure the C build.

## Safety

[Verus](https://github.com/verus-lang/verus) checks every call into C
against the CBMC contract of the C function: each argument points to the
initialized array its permission describes, with the size of the C
parameter, and all arrays of one call are pairwise disjoint. Using the crate
needs no Verus installation; Cargo builds compile none of the proof code.
See the
[verification notes](https://github.com/pq-code-package/mlkem-native/blob/main/rust-bind/verification/README.md)
for what the proof establishes and what it trusts.

C writes its outputs directly into zero-initialized values. Encapsulation
copies the caller's coins and decapsulation copies the ciphertext, because
the two borrowed inputs of each call could otherwise overlap. Both copies are
cleared with `zeroize`. Clearing is best effort: the compiler may leave other
copies of secrets on the stack, for example when they are returned or moved.

## License

Apache-2.0 OR ISC OR MIT.
