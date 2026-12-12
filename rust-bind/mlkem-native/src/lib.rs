// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

#![no_std]
#![deny(unsafe_code)]
// docs.rs builds with `--cfg docsrs` and shows the features each item needs.
#![cfg_attr(docsrs, feature(doc_cfg))]
// The README is the crate documentation for every set of features. Its
// example needs ML-KEM-768 and all operations, so `cargo test` runs it
// (rustdoc sets `doctest` while it collects the examples) only if they are
// enabled.
#![cfg_attr(
    any(
        not(doctest),
        all(
            feature = "mlkem768",
            feature = "keygen",
            feature = "encapsulate",
            feature = "decapsulate"
        )
    ),
    doc = include_str!("../README.md")
)]

use core::ffi::c_int;
use core::fmt;

// All calls into C are in `low_level`, the only module that uses `unsafe`.
#[allow(unsafe_code)]
mod low_level;

/// Why a function of this crate failed: a slice of the wrong length, a key
/// that fails a check of FIPS 203, or an error code of the C library.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum Error {
    /// A slice passed to `import` or `try_from` has the wrong length.
    InvalidLength,
    /// The public key failed the modulus check of FIPS 203, Section 7.2.
    InvalidPublicKey,
    /// The secret key failed the hash check of FIPS 203, Section 7.3.
    InvalidSecretKey,
    /// A native allocation failed. mlkem-native keeps its buffers on the
    /// stack unless it is configured with a custom allocator, which this
    /// crate does not do, so this error does not occur at present.
    OutOfMemory,
    /// mlkem-native returned another error code.
    NativeFailure(i32),
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidLength => formatter.write_str("invalid length"),
            Self::InvalidPublicKey => formatter.write_str("invalid public key"),
            Self::InvalidSecretKey => formatter.write_str("invalid secret key"),
            Self::OutOfMemory => formatter.write_str("native allocation failed"),
            Self::NativeFailure(code) => {
                write!(formatter, "mlkem-native returned unexpected error {code}")
            }
        }
    }
}

impl core::error::Error for Error {}

// `i32::from` does nothing where `c_int` is `i32`, as on most targets, and
// widens the `i16` of AVR and MSP430.
#[allow(clippy::useless_conversion)]
fn map_error(code: c_int) -> Error {
    match code {
        mlkem_native_sys::MLK_ERR_INVALID_PK => Error::InvalidPublicKey,
        mlkem_native_sys::MLK_ERR_INVALID_SK => Error::InvalidSecretKey,
        mlkem_native_sys::MLK_ERR_OUT_OF_MEMORY => Error::OutOfMemory,
        other => Error::NativeFailure(i32::from(other)),
    }
}

/// `Ok(())` for the mlkem-native success code, the matching error otherwise.
fn check(code: c_int) -> Result<(), Error> {
    if code == 0 {
        Ok(())
    } else {
        Err(map_error(code))
    }
}

macro_rules! define_level {
    ($module:ident, $feature:literal, $doc:literal) => {
        // The `cfg` on the module, rather than on the macro call, makes
        // docs.rs show the feature and rustc name it when it is missing.
        #[cfg(feature = $feature)]
        #[doc = $doc]
        pub mod $module {
            use core::fmt;

            use super::Error;
            use super::{check, low_level::$module as low_level};
            use zeroize::{Zeroize, ZeroizeOnDrop};

            /// Size in bytes of the FIPS 203 encoding of a public key.
            pub const PUBLIC_KEY_BYTES: usize = mlkem_native_sys::$module::PUBLIC_KEY_BYTES;
            /// Size in bytes of the FIPS 203 encoding of a secret key.
            pub const SECRET_KEY_BYTES: usize = mlkem_native_sys::$module::SECRET_KEY_BYTES;
            /// Size in bytes of a ciphertext.
            pub const CIPHERTEXT_BYTES: usize = mlkem_native_sys::$module::CIPHERTEXT_BYTES;
            /// Size in bytes of a shared secret.
            pub const SHARED_SECRET_BYTES: usize = mlkem_native_sys::$module::SHARED_SECRET_BYTES;
            /// Number of random bytes that `keypair_derand` takes.
            pub const KEYPAIR_COINS_BYTES: usize = mlkem_native_sys::$module::KEYPAIR_COINS_BYTES;
            /// Number of random bytes that `encapsulate_derand` takes.
            pub const ENCAPSULATION_COINS_BYTES: usize =
                mlkem_native_sys::$module::ENCAPSULATION_COINS_BYTES;

            /// An ML-KEM public key. `import` and `export` convert it from and
            /// to its FIPS 203 encoding; how it is stored is not part of the
            /// API.
            #[derive(Clone, Eq, Hash, PartialEq)]
            pub struct PublicKey([u8; PUBLIC_KEY_BYTES]);

            impl PublicKey {
                /// A placeholder for `keypair_derand` or `import` to fill.
                /// Both `validate_public_key` and `encapsulate_derand` reject
                /// it with [`Error::InvalidPublicKey`].
                pub const fn uninit() -> Self {
                    // Every 12-bit coefficient is 4095, above the modulus 3329.
                    Self([0xff; PUBLIC_KEY_BYTES])
                }

                /// Imports a public key from its FIPS 203 encoding, without
                /// checking it. `validate_public_key` runs the check that
                /// FIPS 203 requires, and `encapsulate_derand` runs it as well.
                ///
                /// # Errors
                ///
                /// [`Error::InvalidLength`] if `bytes` is not
                /// `PUBLIC_KEY_BYTES` long. `self` is then unchanged.
                pub fn import(&mut self, bytes: &[u8]) -> Result<(), Error> {
                    if bytes.len() != PUBLIC_KEY_BYTES {
                        return Err(Error::InvalidLength);
                    }
                    self.0.copy_from_slice(bytes);
                    Ok(())
                }

                /// Exports the FIPS 203 encoding of the public key into
                /// `bytes`.
                pub fn export(&self, bytes: &mut [u8; PUBLIC_KEY_BYTES]) {
                    *bytes = self.0;
                }
            }

            impl fmt::Debug for PublicKey {
                fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                    formatter.write_str("PublicKey(..)")
                }
            }

            /// An ML-KEM secret key, zeroized when dropped. `import` and
            /// `export` convert it from and to its FIPS 203 encoding; how it
            /// is stored is not part of the API.
            pub struct SecretKey([u8; SECRET_KEY_BYTES]);

            impl SecretKey {
                /// A placeholder for `keypair_derand` or `import` to fill.
                /// Both `validate_secret_key` and `decapsulate` reject
                /// it with [`Error::InvalidSecretKey`].
                pub const fn uninit() -> Self {
                    // The stored hash differs from SHA3-256 of the embedded public key.
                    Self([0xff; SECRET_KEY_BYTES])
                }

                /// Imports a secret key from its FIPS 203 encoding, without
                /// checking it. `validate_secret_key` runs the check that
                /// FIPS 203 requires, and `decapsulate` runs it as well.
                ///
                /// The caller's `bytes` are a copy that this type's drop-time
                /// zeroization does not cover.
                ///
                /// # Errors
                ///
                /// [`Error::InvalidLength`] if `bytes` is not
                /// `SECRET_KEY_BYTES` long. `self` is then unchanged.
                pub fn import(&mut self, bytes: &[u8]) -> Result<(), Error> {
                    if bytes.len() != SECRET_KEY_BYTES {
                        return Err(Error::InvalidLength);
                    }
                    self.0.copy_from_slice(bytes);
                    Ok(())
                }

                /// Exports the FIPS 203 encoding of the secret key into
                /// `bytes`, which this type's drop-time zeroization does not
                /// cover.
                pub fn export(&self, bytes: &mut [u8; SECRET_KEY_BYTES]) {
                    *bytes = self.0;
                }
            }

            impl Drop for SecretKey {
                fn drop(&mut self) {
                    self.0.zeroize();
                }
            }

            impl ZeroizeOnDrop for SecretKey {}

            impl fmt::Debug for SecretKey {
                fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                    formatter.write_str("SecretKey([REDACTED])")
                }
            }

            /// An encoded ML-KEM ciphertext.
            #[derive(Clone, Eq, Hash, PartialEq)]
            pub struct Ciphertext([u8; CIPHERTEXT_BYTES]);

            impl Ciphertext {
                /// A placeholder for `encapsulate_derand` to fill.
                /// Decapsulation accepts every ciphertext of this length,
                /// including the placeholder.
                pub const fn uninit() -> Self {
                    Self([0xff; CIPHERTEXT_BYTES])
                }

                /// Imports an encoded ciphertext. Every encoding is accepted:
                /// for a malformed ciphertext, `decapsulate` returns an
                /// unrelated shared secret (implicit rejection).
                pub const fn from_bytes(bytes: [u8; CIPHERTEXT_BYTES]) -> Self {
                    Self(bytes)
                }

                /// Borrows the encoded ciphertext bytes.
                pub const fn as_bytes(&self) -> &[u8; CIPHERTEXT_BYTES] {
                    &self.0
                }
            }

            /// Imports an encoded ciphertext from a slice.
            impl TryFrom<&[u8]> for Ciphertext {
                type Error = Error;

                fn try_from(bytes: &[u8]) -> Result<Self, Error> {
                    let bytes = <[u8; CIPHERTEXT_BYTES]>::try_from(bytes)
                        .map_err(|_| Error::InvalidLength)?;
                    Ok(Self(bytes))
                }
            }

            impl fmt::Debug for Ciphertext {
                fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                    formatter.write_str("Ciphertext(..)")
                }
            }

            /// A 32-byte ML-KEM shared secret, zeroized when dropped.
            pub struct SharedSecret([u8; SHARED_SECRET_BYTES]);

            impl SharedSecret {
                /// A placeholder for `encapsulate_derand` or `decapsulate` to
                /// fill, not uninitialized memory. It is not the shared secret
                /// of any ciphertext.
                pub const fn uninit() -> Self {
                    Self([0; SHARED_SECRET_BYTES])
                }

                /// Borrows the shared-secret bytes for use by a KDF or
                /// containing protocol.
                ///
                /// Copies made by the caller are not covered by this type's
                /// drop-time zeroization.
                pub const fn as_bytes(&self) -> &[u8; SHARED_SECRET_BYTES] {
                    &self.0
                }
            }

            impl Drop for SharedSecret {
                fn drop(&mut self) {
                    self.0.zeroize();
                }
            }

            impl ZeroizeOnDrop for SharedSecret {}

            impl fmt::Debug for SharedSecret {
                fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                    formatter.write_str("SharedSecret([REDACTED])")
                }
            }

            /// Runs the modulus check of FIPS 203, Section 7.2: every
            /// coefficient of the public key must be below q.
            ///
            /// # Errors
            ///
            /// [`Error::InvalidPublicKey`] if a coefficient is out of range,
            /// and [`Error::OutOfMemory`] if a native allocation fails, which
            /// does not occur at present.
            #[cfg(feature = "encapsulate")]
            pub fn validate_public_key(public_key: &PublicKey) -> Result<(), Error> {
                check(low_level::check_pk(&public_key.0))
            }

            /// Runs the hash check of FIPS 203, Section 7.3: the hash of the
            /// public key embedded in the secret key must match the hash
            /// stored next to it. This does not check that the rest of the
            /// secret key belongs to that public key.
            ///
            /// # Errors
            ///
            /// [`Error::InvalidSecretKey`] if the hashes differ, and
            /// [`Error::OutOfMemory`] if a native allocation fails, which does
            /// not occur at present.
            #[cfg(feature = "decapsulate")]
            pub fn validate_secret_key(secret_key: &SecretKey) -> Result<(), Error> {
                check(low_level::check_sk(&secret_key.0))
            }

            /// Generates a key pair in `public_key` and `secret_key`.
            /// Both outputs are zeroized on error.
            ///
            /// # Security
            ///
            /// Generate 64 fresh, uniformly random bytes with a cryptographically
            /// secure RNG for each call. Keep `coins` secret.
            ///
            /// Callers requiring the FIPS 140-3 pairwise consistency test
            /// must perform it separately.
            ///
            /// # Errors
            ///
            /// [`Error::OutOfMemory`] if a native allocation fails, which does
            /// not occur at present.
            #[cfg(feature = "keygen")]
            pub fn keypair_derand(
                coins: &[u8; KEYPAIR_COINS_BYTES],
                public_key: &mut PublicKey,
                secret_key: &mut SecretKey,
            ) -> Result<(), Error> {
                let result = check(low_level::keypair_derand(
                    &mut public_key.0,
                    &mut secret_key.0,
                    coins,
                ));
                // C leaves each output unchanged or zeroized; zeroize both, so
                // that no output keeps an old value.
                if result.is_err() {
                    public_key.0.zeroize();
                    secret_key.0.zeroize();
                }
                result
            }

            /// Encapsulates to `public_key`, writing `ciphertext` and
            /// `shared_secret`. Both outputs are zeroized on error.
            ///
            /// # Security
            ///
            /// Generate 32 fresh, uniformly random bytes with a cryptographically
            /// secure RNG for each call. Keep `coins` secret.
            ///
            /// # Errors
            ///
            /// [`Error::InvalidPublicKey`] if `public_key` fails the check of
            /// `validate_public_key`, and [`Error::OutOfMemory`] if a native
            /// allocation fails, which does not occur at present.
            #[cfg(feature = "encapsulate")]
            pub fn encapsulate_derand(
                public_key: &PublicKey,
                coins: &[u8; ENCAPSULATION_COINS_BYTES],
                ciphertext: &mut Ciphertext,
                shared_secret: &mut SharedSecret,
            ) -> Result<(), Error> {
                let result = check(low_level::enc_derand(
                    &mut ciphertext.0,
                    &mut shared_secret.0,
                    &public_key.0,
                    coins,
                ));
                if result.is_err() {
                    ciphertext.0.zeroize();
                    shared_secret.0.zeroize();
                }
                result
            }

            /// Decapsulates `ciphertext` with `secret_key`, writing
            /// `shared_secret`. The output is zeroized on error.
            ///
            /// Every ciphertext is accepted: for a malformed one, ML-KEM's
            /// implicit rejection gives an unrelated shared secret instead of
            /// an error.
            ///
            /// # Errors
            ///
            /// [`Error::InvalidSecretKey`] if `secret_key` fails the check of
            /// `validate_secret_key`, and [`Error::OutOfMemory`] if a native
            /// allocation fails, which does not occur at present.
            #[cfg(feature = "decapsulate")]
            pub fn decapsulate(
                secret_key: &SecretKey,
                ciphertext: &Ciphertext,
                shared_secret: &mut SharedSecret,
            ) -> Result<(), Error> {
                let result = check(low_level::dec(
                    &mut shared_secret.0,
                    ciphertext.as_bytes(),
                    &secret_key.0,
                ));
                if result.is_err() {
                    shared_secret.0.zeroize();
                }
                result
            }
        }
    };
}

define_level!(
    mlkem512,
    "mlkem512",
    "ML-KEM-512, NIST security category 1."
);
define_level!(
    mlkem768,
    "mlkem768",
    "ML-KEM-768, NIST security category 3."
);
define_level!(
    mlkem1024,
    "mlkem1024",
    "ML-KEM-1024, NIST security category 5."
);
