[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# mlkem-native

[![License: Apache](https://img.shields.io/badge/license-Apache--2.0-green.svg)](https://www.apache.org/licenses/LICENSE-2.0)
[![License: ISC](https://img.shields.io/badge/License-ISC-blue.svg)](https://opensource.org/licenses/ISC)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)

This crate provides safe Rust bindings to [mlkem-native](https://github.com/pq-code-package/mlkem-native), a C90 implementation of
ML-KEM ([FIPS 203](https://csrc.nist.gov/pubs/fips/203/final)). It is `no_std` and does not allocate.

The crate builds mlkem-native's portable C backend from source. The native backends are not supported yet.

mlkem-native is supported by the [Post-Quantum Cryptography Alliance](https://pqca.org/) as part of the [Linux Foundation](https://linuxfoundation.org/).

**WARNING:** The API of this crate is not yet stable: breaking changes may be made in new minor versions, such as 0.1 to 0.2.
This concerns the Rust bindings only. The underlying C library, mlkem-native, is production-ready.

## Quickstart

You need Rust 1.85 or later and a C compiler. Add the following to your `Cargo.toml`:

```toml
[dependencies]
mlkem-native = "0.1"
getrandom = "0.4" # Random bytes from the operating system
zeroize = "1"     # Clears the random bytes after use
```

```rust
use mlkem_native::mlkem768;
use zeroize::Zeroizing;

fn main() -> Result<(), mlkem_native::Error> {
    // Receiver: generate a key pair.
    let mut coins = Zeroizing::new([0; mlkem768::KEYPAIR_COINS_BYTES]);
    getrandom::fill(&mut *coins).expect("no random numbers");

    let mut public_key = mlkem768::PublicKey::uninit();
    let mut secret_key = mlkem768::SecretKey::uninit();
    mlkem768::keypair_derand(&coins, &mut public_key, &mut secret_key)?;

    // Sender: encapsulate to the receiver's public key.
    let mut coins = Zeroizing::new([0; mlkem768::ENCAPSULATION_COINS_BYTES]);
    getrandom::fill(&mut *coins).expect("no random numbers");

    let mut ciphertext = mlkem768::Ciphertext::uninit();
    let mut sender_secret = mlkem768::SharedSecret::uninit();
    mlkem768::encapsulate_derand(&public_key, &coins, &mut ciphertext, &mut sender_secret)?;

    // Receiver: decapsulate the ciphertext.
    let mut receiver_secret = mlkem768::SharedSecret::uninit();
    mlkem768::decapsulate(&secret_key, &ciphertext, &mut receiver_secret)?;

    assert_eq!(sender_secret.as_bytes(), receiver_secret.as_bytes());
    Ok(())
}
```

See [examples](https://github.com/pq-code-package/mlkem-native/tree/main/rust-bind/examples) for more.

## Usage

Each parameter set has its own module with the same types and functions:

| Module | Security category | Public key | Secret key | Ciphertext |
| --- | --- | --- | --- | --- |
| `mlkem512` | 1 | 800 bytes | 1632 bytes | 768 bytes |
| `mlkem768` | 3 | 1184 bytes | 2400 bytes | 1088 bytes |
| `mlkem1024` | 5 | 1568 bytes | 3168 bytes | 1568 bytes |

Functions write their results into values provided by the caller, which you create with `uninit()`.
On error, key generation, encapsulation and decapsulation zeroize all their outputs.

### Where do I get the random bytes from?

The API is deterministic: you pass the random bytes ("coins") to `keypair_derand` and `encapsulate_derand`.
They must be fresh for every call, kept secret, and come from a cryptographically secure source, such as the
operating system or a hardware random number generator.

### How do I send or store keys?

Use `export` and `import`, which write and read the FIPS 203 encoding:

```rust
use mlkem_native::{mlkem768, Error};

fn public_key_to_bytes(key: &mlkem768::PublicKey) -> [u8; mlkem768::PUBLIC_KEY_BYTES] {
    let mut bytes = [0; mlkem768::PUBLIC_KEY_BYTES];
    key.export(&mut bytes);
    bytes
}

fn public_key_from_bytes(bytes: &[u8]) -> Result<mlkem768::PublicKey, Error> {
    let mut key = mlkem768::PublicKey::uninit();
    key.import(bytes)?; // checks the length only
    mlkem768::validate_public_key(&key)?;
    Ok(key)
}
```

Validating after `import` is optional: encapsulation and decapsulation always check the key. Secret keys work the
same way, using `validate_secret_key`. Exported secret keys are not cleared for you; consider wrapping them in `Zeroizing`.

For ciphertexts, use `as_bytes`, and `from_bytes` (from an array) or `try_from` (from a slice).

### What happens if a ciphertext is invalid?

`decapsulate` does _not_ return an error. As FIPS 203 requires, it returns a shared secret unrelated to the
sender's (implicit rejection). Your protocol needs to handle the case that the two secrets differ.

### Can I build only the parts I need?

Yes. By default, all parameter sets and operations are built. To select them, disable the default features and
enable at least one parameter set and one operation. For example, for ML-KEM-768 encapsulation only:

```toml
[dependencies]
mlkem-native = { version = "0.1", default-features = false, features = ["mlkem768", "encapsulate"] }
```

| Feature | Provides |
| --- | --- |
| `mlkem512`, `mlkem768`, `mlkem1024` | The module of the parameter set |
| `keygen` | `keypair_derand` |
| `encapsulate` | `encapsulate_derand`, `validate_public_key` |
| `decapsulate` | `decapsulate`, `validate_secret_key` |

### Can I use functions that return their results?

Not directly, as returning secrets can leave copies of them on the stack. If you prefer such an API, see
[examples/kem_trait](https://github.com/pq-code-package/mlkem-native/tree/main/rust-bind/examples/kem_trait)
for how to build one on top of this crate, using the traits of the `kem` crate.

### Does the crate run a pairwise consistency test (PCT)?

No. If you need the PCT of FIPS 140-3 after key generation, you need to run it yourself.

### Can I configure the C build?

Yes. Set `CC` and `CFLAGS` to select the C compiler and its flags. In addition, there are two `--cfg` options, which
most applications do not need:

| Option | Effect |
| --- | --- |
| `--cfg mlkem_native_no_asm` | Build the C code without inline assembly |
| `--cfg mlkem_native_serial_fips202` | Generate the public matrix one entry at a time instead of four; may be slower |

Set them through `RUSTFLAGS` or `.cargo/config.toml`, for example:

```bash
RUSTFLAGS="--cfg mlkem_native_no_asm" cargo build --release
```

See [mlkem-native-sys](https://github.com/pq-code-package/mlkem-native/blob/main/rust-bind/mlkem-native-sys/README.md) for more information, including cross-compilation.

## Formal Verification

mlkem-native's C code, which this crate builds, is proved memory-safe and type-safe using CBMC. The Rust code in this
crate is not yet covered by proofs. mlkem-native's AArch64 and x86_64 assembly is proved functionally correct, memory-safe,
and constant-time using HOL-Light; this crate does not yet use the assembly, so it does not yet benefit from those proofs.
See [mlkem-native](https://github.com/pq-code-package/mlkem-native#formal-verification) for details.

## Security

mlkem-native's C code is hardened against timing side channels, and tested for secret-dependent branches, memory accesses and
variable-latency instructions using `valgrind`. Those tests run on mlkem-native's own builds, not on the builds of this crate.
See [mlkem-native](https://github.com/pq-code-package/mlkem-native#security) for details, including the assumptions on the target and the attacks that are out of scope.

**Comparing shared secrets.** `SharedSecret` does not implement `==`. If you need to compare shared secrets, do so in constant
time, for example using the `subtle` crate.

**Zeroization.** Secret keys and shared secrets are zeroized when dropped, but this does not eliminate leakage of secret data on
the stack. In particular, the compiler may leave copies behind when you move them; pass references where you can.

## Have a Question?

If you think you have found a security bug, please report the vulnerability through
Github's [private vulnerability reporting](https://github.com/pq-code-package/mlkem-native/security). Please do **not**
create a public GitHub issue.

If you have any other question / non-security related issue / feature request, please open a
[GitHub issue](https://github.com/pq-code-package/mlkem-native/issues).
