[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# mlkem-native

`no_std`, alloc-free, deterministic Rust binding for
[mlkem-native](https://github.com/pq-code-package/mlkem-native), a secure,
fast and portable implementation of the
[ML-KEM / FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) post-quantum
cryptography standard under the
[Post-Quantum Cryptography Alliance](https://pqca.org/) and the
[Linux Foundation](https://linuxfoundation.org/).

The crate builds mlkem-native's portable C from source through
[`mlkem-native-sys`](https://crates.io/crates/mlkem-native-sys), so it needs
a C compiler. A randomized API, the Pairwise Consistency Test (PCT) and
mlkem-native's native backends are presently out of scope.

## Use

The example below takes its coins from the operating system through the
`getrandom` crate, and clears them with the `zeroize` crate:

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
    // Receiver: generate a key pair from 64 fresh random bytes. They give
    // the secret key, so `Zeroizing` clears them when they go out of scope.
    let mut coins = Zeroizing::new([0; mlkem768::KEYPAIR_COINS_BYTES]);
    getrandom::fill(&mut *coins).expect("no random numbers");

    let (public_key, secret_key) = mlkem768::keypair_derand(&coins)?;

    // Sender: encapsulate a shared secret to the public key, from 32 fresh
    // random bytes. They give the shared secret, so clear them as well.
    let mut coins = Zeroizing::new([0; mlkem768::ENCAPSULATION_COINS_BYTES]);
    getrandom::fill(&mut *coins).expect("no random numbers");

    let (ciphertext, sender_secret) = mlkem768::encapsulate_derand(&public_key, &coins)?;

    // Receiver: decapsulate the ciphertext.
    let receiver_secret = mlkem768::decapsulate(&secret_key, &ciphertext)?;
    assert_eq!(sender_secret.as_bytes(), receiver_secret.as_bytes());
    Ok(())
}
```

Without an operating system, take the coins from a hardware random number
generator or another cryptographically secure source.

The minimum supported Rust version is 1.85.

## API

```text
mlkem_native
├── Error
└── mlkem512, mlkem768, mlkem1024    one module per enabled parameter set
    ├── keypair_derand(&coins)                 -> (PublicKey, SecretKey)
    ├── encapsulate_derand(&PublicKey, &coins) -> (Ciphertext, SharedSecret)
    ├── decapsulate(&SecretKey, &Ciphertext)   -> SharedSecret
    ├── keypair_derand_into, encapsulate_derand_into, decapsulate_into
    │                                          the same, into &mut outputs
    ├── validate_public_key(&PublicKey)
    ├── validate_secret_key(&SecretKey)
    ├── PublicKey, SecretKey, Ciphertext, SharedSecret
    └── PUBLIC_KEY_BYTES, SECRET_KEY_BYTES, CIPHERTEXT_BYTES,
        SHARED_SECRET_BYTES, KEYPAIR_COINS_BYTES, ENCAPSULATION_COINS_BYTES
```

Every function returns `Result<_, Error>`. `keypair_derand` needs the
`keygen` feature, `encapsulate_derand` and `validate_public_key` need
`encapsulate`, and `decapsulate` and `validate_secret_key` need
`decapsulate`; each `_into` function needs the feature of the function it
mirrors. `zeroed()` gives an all-zero value of each type for the `_into`
functions to fill, which on error zeroize all their outputs. Such a value
is a slot, not a key: an all-zero public key passes `validate_public_key`,
but encapsulating to it reveals the shared secret.

| Type | Returned by | Imported with | Zeroized on drop | `Clone` |
| --- | --- | --- | --- | --- |
| `PublicKey` | `keypair_derand` | `from_bytes`, `try_from(&[u8])` | no | yes |
| `SecretKey` | `keypair_derand` | `from_bytes`, `try_from(&[u8])`, `copy_from_slice` | yes | no |
| `Ciphertext` | `encapsulate_derand` | `from_bytes`, `try_from(&[u8])` | no | yes |
| `SharedSecret` | `encapsulate_derand`, `decapsulate` | | yes | no |

`as_bytes` returns the encoding of each value. `from_bytes` imports one from
an array, and `try_from` from a slice of the right length, failing with
`Error::InvalidLength` otherwise; neither checks the value.
`SecretKey::copy_from_slice` imports from a slice into a key the caller
owns, which, unlike `try_from`, leaves no moved copy of the key on the
stack. `validate_public_key` and `validate_secret_key` run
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

To choose, turn off the defaults and list what you need: at least one
parameter set and one operation, or the build fails. For example, a sender
that only encapsulates with ML-KEM-768:

```toml
[dependencies]
mlkem-native = { version = "0.1", default-features = false, features = ["mlkem768", "encapsulate"] }
```

Two `--cfg` options change the C build for the whole program. They come from
`RUSTFLAGS` or `.cargo/config.toml`, so only the final build sets them, not a
dependency:

| Option | Effect |
| --- | --- |
| `--cfg mlkem_native_no_asm` | No inline assembly in the C code: value barriers use a volatile global instead (see `mlkem/src/verify.h` in the mlkem-native repository), and zeroization a C loop |
| `--cfg mlkem_native_serial_fips202` | Generates the public matrix one entry at a time instead of four at once (`MLK_CONFIG_SERIAL_FIPS202_ONLY`); may be slower. In C, this serves FIPS-202 accelerators with a single Keccak state, which the bindings cannot use yet |

```sh
RUSTFLAGS="--cfg mlkem_native_no_asm" cargo build --release
```

The C compiler and its flags follow `CC` and `CFLAGS`, as in other crates
that build C. The
[`mlkem-native-sys` README](https://github.com/pq-code-package/mlkem-native/blob/main/rust-bind/mlkem-native-sys/README.md)
describes the C build.

The C build follows Cargo's `opt-level`, so debug builds run unoptimized C.
To optimize it in debug builds as well, add to the application's
`Cargo.toml`:

```toml
[profile.dev.package.mlkem-native-sys]
opt-level = 3
```

## Safety

The only `unsafe` code in the crate is the calls into C, in a private
module. Each call passes arrays of the sizes the C function expects. The CBMC
contracts of the C functions also require the arrays of one call to be
disjoint. Rust's borrow rules ensure this for the outputs, which C writes into
zero-initialized values. The two inputs of `encapsulate_derand` could overlap,
and so could the two of `decapsulate`, so the smaller of each pair, the coins
and the ciphertext, is passed to C as a local copy. The copy of the coins is
cleared with `zeroize` after the call.

The C code is written to run in constant time: no branch, memory access or
variable-time instruction depends on secret data, including whether
`decapsulate` rejects a ciphertext. mlkem-native tests this with valgrind,
for its own C builds rather than this crate's. The bindings build portable
C only, so the HOL Light proofs of mlkem-native's assembly do not apply.
The [Security section](https://github.com/pq-code-package/mlkem-native#security)
of mlkem-native's README lists the assumptions, such as constant-time
multiplication. `SharedSecret` has no `==`: compare shared secrets in
constant time, for example with the `subtle` crate.

Secret keys and shared secrets are cleared when dropped. The coins are as
secret as the keys and shared secrets they determine: clear them after the
call. Clearing is best effort: the compiler may leave other copies of secrets
on the stack, for example when they are returned or moved. The `_into`
functions avoid the copies that returning makes: C writes straight into
values the caller owns.

## License

Apache-2.0 OR ISC OR MIT.
