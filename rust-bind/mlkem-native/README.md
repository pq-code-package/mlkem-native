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

The example below takes its coins from the operating system through the
`getrandom` crate:

```toml
[dependencies]
mlkem-native = "0.1"
getrandom = "0.3"
```

```rust
use mlkem_native::{mlkem768, Error};

fn main() -> Result<(), Error> {
    // Fresh coins from the operating system's random number generator, here
    // through the `getrandom` crate. Never reuse coins.
    let mut keypair_coins = [0; mlkem768::KEYPAIR_COINS_BYTES];
    getrandom::fill(&mut keypair_coins).expect("no random numbers");
    let mut encapsulation_coins = [0; mlkem768::ENCAPSULATION_COINS_BYTES];
    getrandom::fill(&mut encapsulation_coins).expect("no random numbers");

    // Receiver: generate a key pair and publish the public key.
    let (public_key, secret_key) = mlkem768::keypair_derand(&keypair_coins)?;
    // Sender: encapsulate a shared secret to the public key.
    let (ciphertext, sender_secret) =
        mlkem768::encapsulate_derand(&public_key, &encapsulation_coins)?;
    // Receiver: decapsulate the ciphertext.
    let receiver_secret = mlkem768::decapsulate(&secret_key, &ciphertext)?;

    assert_eq!(sender_secret.as_bytes(), receiver_secret.as_bytes());
    Ok(())
}
```

The minimum supported Rust version is 1.85.

## API

```text
mlkem_native
├── Error
└── mlkem512, mlkem768, mlkem1024    one module per enabled parameter set
    ├── keypair_derand(&coins)                 -> (PublicKey, SecretKey)
    ├── encapsulate_derand(&PublicKey, &coins) -> (Ciphertext, SharedSecret)
    ├── decapsulate(&SecretKey, &Ciphertext)   -> SharedSecret
    ├── validate_public_key(&PublicKey)
    ├── validate_secret_key(&SecretKey)
    ├── PublicKey, SecretKey, Ciphertext, SharedSecret
    └── PUBLIC_KEY_BYTES, SECRET_KEY_BYTES, CIPHERTEXT_BYTES,
        SHARED_SECRET_BYTES, KEYPAIR_COINS_BYTES, ENCAPSULATION_COINS_BYTES
```

Every function returns `Result<_, Error>`. `keypair_derand` needs the
`keygen` feature, `encapsulate_derand` and `validate_public_key` need
`encapsulate`, and `decapsulate` and `validate_secret_key` need
`decapsulate`.

| Type | Returned by | Imported with | Zeroized on drop | `Clone` |
| --- | --- | --- | --- | --- |
| `PublicKey` | `keypair_derand` | `from_bytes`, `try_from(&[u8])` | no | yes |
| `SecretKey` | `keypair_derand` | `from_bytes`, `try_from(&[u8])` | yes | no |
| `Ciphertext` | `encapsulate_derand` | `from_bytes`, `try_from(&[u8])` | no | yes |
| `SharedSecret` | `encapsulate_derand`, `decapsulate` | | yes | no |

`as_bytes` returns the encoding of each value. `from_bytes` imports one from
an array, and `try_from` from a slice of the right length, failing with
`Error::InvalidLength` otherwise; neither checks the value. `SecretKey`'s
`try_from` copies the bytes straight into the key, with no intermediate
array. `validate_public_key` and `validate_secret_key` run
the checks that FIPS 203 requires: the modulus check of a public key (every
coefficient below q) and the hash check of a secret key (the hash of the
embedded public key matches the hash stored next to it). The hash check does
not show that the rest of the secret key belongs to its public key.
`encapsulate_derand` and `decapsulate` run the same checks and fail with
`Error::InvalidPublicKey` or `Error::InvalidSecretKey`. Ciphertexts need no
check because ML-KEM uses implicit rejection: for a malformed ciphertext,
`decapsulate` returns an unrelated shared secret instead of an error.

## Configuration

Cargo features select what the crate builds. The defaults are all three
parameter sets with all operations:

```toml
[dependencies]
mlkem-native = "0.1"
```

| Feature | Selects | Example |
| --- | --- | --- |
| `mlkem512`, `mlkem768`, `mlkem1024` | Parameter sets, in any combination | [`single_level`](https://github.com/pq-code-package/mlkem-native/tree/main/rust-bind/examples/single_level), [`multi_level`](https://github.com/pq-code-package/mlkem-native/tree/main/rust-bind/examples/multi_level) |
| `keygen`, `encapsulate`, `decapsulate` | Operations, in any combination | [`encapsulate_only`](https://github.com/pq-code-package/mlkem-native/tree/main/rust-bind/examples/encapsulate_only), [`decapsulate_only`](https://github.com/pq-code-package/mlkem-native/tree/main/rust-bind/examples/decapsulate_only) |
| `native` | Assembly for the target CPU, where available | |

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

Two `--cfg` options change the C build for the whole program. They come from
`RUSTFLAGS` or `.cargo/config.toml`, so only the final build sets them, not a
dependency:

| Option | Effect |
| --- | --- |
| `--cfg mlkem_native_no_asm` | Portable C without any assembly, including inline assembly; overrides `native` |
| `--cfg mlkem_native_serial_fips202` | One Keccak computation at a time instead of four in parallel; slower |

```sh
RUSTFLAGS="--cfg mlkem_native_no_asm" cargo build --release
```

The C compiler and its flags follow `CC` and `CFLAGS`, as in other crates
that build C. The
[`mlkem-native-sys` README](https://github.com/pq-code-package/mlkem-native/blob/main/rust-bind/mlkem-native-sys/README.md)
describes how the features configure the C build.

## Safety

The only `unsafe` code in the crate is the calls into C, in a private
module. Each call passes arrays of the sizes the C function expects. The CBMC
contracts of the C functions also require the arrays of one call to be
disjoint. Rust's borrow rules ensure this for the outputs, which C writes into
zero-initialized values. The two inputs of `encapsulate_derand` could overlap,
and so could the two of `decapsulate`, so the smaller of each pair, the coins
and the ciphertext, is passed to C as a local copy. The copy of the coins is
cleared with `zeroize` after the call.

Secret keys and shared secrets are cleared when dropped. The coins are as
secret as the keys and shared secrets they determine: clear them after the
call. Clearing is best effort: the compiler may leave other copies of secrets
on the stack, for example when they are returned or moved.

## License

Apache-2.0 OR ISC OR MIT.
