// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

#![cfg_attr(not(verus_keep_ghost), no_std)]
#![deny(unsafe_op_in_unsafe_fn)]
// Only the functions in `ffi` and `low_level`, which Verus trusts or
// verifies, may use `unsafe`; scripts/verify-verus checks each
// `allow(unsafe_code)`.
#![deny(unsafe_code)]
// The README's example needs ML-KEM-1024 and all operations.
#![cfg_attr(
    all(
        feature = "mlkem1024",
        feature = "keygen",
        feature = "encapsulate",
        feature = "decapsulate"
    ),
    doc = include_str!("../README.md")
)]
#![cfg_attr(
    not(all(
        feature = "mlkem1024",
        feature = "keygen",
        feature = "encapsulate",
        feature = "decapsulate"
    )),
    doc = "Safe deterministic Rust wrappers for mlkem-native."
)]

use core::fmt;

#[macro_use]
mod ghost;
#[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
mod ffi;
#[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
mod low_level;
#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
mod ptr;

/// An error returned by mlkem-native.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Error {
    /// The public key failed validation.
    InvalidPublicKey,
    /// The secret key failed validation.
    InvalidSecretKey,
    /// A configured native allocator failed.
    OutOfMemory,
    /// mlkem-native returned another error code.
    NativeFailure(i32),
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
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

#[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
fn map_error(code: i32) -> Error {
    match code {
        mlkem_native_sys::MLK_ERR_INVALID_PK => Error::InvalidPublicKey,
        mlkem_native_sys::MLK_ERR_INVALID_SK => Error::InvalidSecretKey,
        mlkem_native_sys::MLK_ERR_OUT_OF_MEMORY => Error::OutOfMemory,
        other => Error::NativeFailure(other),
    }
}

/// `Ok(())` for the mlkem-native success code, the matching error otherwise.
#[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
fn check(code: i32) -> Result<(), Error> {
    if code == 0 {
        Ok(())
    } else {
        Err(map_error(code))
    }
}

#[cfg(any(feature = "mlkem512", feature = "mlkem768", feature = "mlkem1024"))]
macro_rules! define_level {
    ($module:ident) => {
        pub mod $module {
            #[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
            use core::fmt;

            #[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
            use super::{check, low_level::$module as low_level, Error};
            #[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
            use zeroize::{Zeroize, ZeroizeOnDrop};

            /// Size in bytes of an encoded public key.
            pub const PUBLIC_KEY_BYTES: usize = mlkem_native_sys::$module::ENCAPSULATION_KEY_BYTES;
            /// Size in bytes of an encoded secret key.
            pub const SECRET_KEY_BYTES: usize = mlkem_native_sys::$module::DECAPSULATION_KEY_BYTES;
            /// Size in bytes of a ciphertext.
            pub const CIPHERTEXT_BYTES: usize = mlkem_native_sys::$module::CIPHERTEXT_BYTES;
            /// Size in bytes of a shared secret.
            pub const SHARED_SECRET_BYTES: usize = mlkem_native_sys::$module::SHARED_SECRET_BYTES;
            /// Number of random bytes required by [`keypair_derand`].
            pub const KEYPAIR_COINS_BYTES: usize =
                mlkem_native_sys::$module::KEY_GENERATION_COINS_BYTES;
            /// Number of random bytes required by [`enc_derand`].
            pub const ENCAPSULATION_COINS_BYTES: usize =
                mlkem_native_sys::$module::ENCAPSULATION_COINS_BYTES;

            /// An encoded ML-KEM public key.
            #[cfg(any(feature = "keygen", feature = "encapsulate"))]
            #[derive(Clone, Eq, PartialEq)]
            pub struct PublicKey([u8; PUBLIC_KEY_BYTES]);

            #[cfg(any(feature = "keygen", feature = "encapsulate"))]
            impl PublicKey {
                /// Validates and imports an encoded public key.
                #[cfg(feature = "encapsulate")]
                pub fn from_bytes(bytes: [u8; PUBLIC_KEY_BYTES]) -> Result<Self, Error> {
                    check_pk(&bytes)?;
                    Ok(Self(bytes))
                }

                /// Borrows the encoded public-key bytes.
                pub fn as_bytes(&self) -> &[u8; PUBLIC_KEY_BYTES] {
                    &self.0
                }
            }

            #[cfg(any(feature = "keygen", feature = "encapsulate"))]
            impl fmt::Debug for PublicKey {
                fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                    formatter.write_str("PublicKey(..)")
                }
            }

            /// An encoded ML-KEM secret key.
            #[cfg(any(feature = "keygen", feature = "decapsulate"))]
            pub struct SecretKey([u8; SECRET_KEY_BYTES]);

            #[cfg(any(feature = "keygen", feature = "decapsulate"))]
            impl SecretKey {
                /// Validates and imports an encoded secret key.
                #[cfg(feature = "decapsulate")]
                pub fn from_bytes(bytes: [u8; SECRET_KEY_BYTES]) -> Result<Self, Error> {
                    let secret_key = Self(bytes);
                    check_sk(secret_key.as_bytes())?;
                    Ok(secret_key)
                }

                /// Borrows the encoded secret-key bytes.
                ///
                /// Copies made by the caller are not covered by this type's
                /// drop-time zeroization.
                pub fn as_bytes(&self) -> &[u8; SECRET_KEY_BYTES] {
                    &self.0
                }
            }

            #[cfg(any(feature = "keygen", feature = "decapsulate"))]
            impl Drop for SecretKey {
                fn drop(&mut self) {
                    self.0.zeroize();
                }
            }

            #[cfg(any(feature = "keygen", feature = "decapsulate"))]
            impl ZeroizeOnDrop for SecretKey {}

            #[cfg(any(feature = "keygen", feature = "decapsulate"))]
            impl fmt::Debug for SecretKey {
                fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                    formatter.write_str("SecretKey([REDACTED])")
                }
            }

            /// An encoded ML-KEM ciphertext.
            #[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
            pub struct Ciphertext([u8; CIPHERTEXT_BYTES]);

            #[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
            impl Ciphertext {
                /// Imports a correctly sized ciphertext.
                pub const fn from_bytes(bytes: [u8; CIPHERTEXT_BYTES]) -> Self {
                    Self(bytes)
                }

                /// Borrows the encoded ciphertext bytes.
                pub fn as_bytes(&self) -> &[u8; CIPHERTEXT_BYTES] {
                    &self.0
                }
            }

            #[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
            impl Drop for Ciphertext {
                fn drop(&mut self) {
                    self.0.zeroize();
                }
            }

            #[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
            impl ZeroizeOnDrop for Ciphertext {}

            #[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
            impl fmt::Debug for Ciphertext {
                fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                    formatter.write_str("Ciphertext(..)")
                }
            }

            /// A 32-byte ML-KEM shared secret.
            #[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
            pub struct SharedSecret([u8; SHARED_SECRET_BYTES]);

            #[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
            impl SharedSecret {
                /// Borrows the shared-secret bytes for use by a KDF or
                /// containing protocol.
                ///
                /// Copies made by the caller are not covered by this type's
                /// drop-time zeroization.
                pub fn as_bytes(&self) -> &[u8; SHARED_SECRET_BYTES] {
                    &self.0
                }
            }

            #[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
            impl Drop for SharedSecret {
                fn drop(&mut self) {
                    self.0.zeroize();
                }
            }

            #[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
            impl ZeroizeOnDrop for SharedSecret {}

            #[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
            impl fmt::Debug for SharedSecret {
                fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                    formatter.write_str("SharedSecret([REDACTED])")
                }
            }

            /// Checks the FIPS 203 public-key modulus condition.
            #[cfg(feature = "encapsulate")]
            pub fn check_pk(public_key: &[u8; PUBLIC_KEY_BYTES]) -> Result<(), Error> {
                check(low_level::check_pk(public_key))
            }

            /// Checks the FIPS 203 secret-key hash condition.
            #[cfg(feature = "decapsulate")]
            pub fn check_sk(secret_key: &[u8; SECRET_KEY_BYTES]) -> Result<(), Error> {
                check(low_level::check_sk(secret_key))
            }

            /// Deterministically generates a key pair from 64 uniformly random
            /// bytes.
            ///
            /// # Security
            ///
            /// `coins` must be 64 fresh, uniformly random bytes from a
            /// cryptographically secure source. The key pair is a function of
            /// `coins`: the same coins always give the same keys, so anyone
            /// who knows or can guess them has the secret key. Never reuse
            /// coins or derive them from other key material.
            #[cfg(feature = "keygen")]
            pub fn keypair_derand(
                coins: &[u8; KEYPAIR_COINS_BYTES],
            ) -> Result<(PublicKey, SecretKey), Error> {
                // C writes the outputs directly into the returned values. On
                // failure, `secret_key` is zeroized when it is dropped.
                let mut public_key = PublicKey([0; PUBLIC_KEY_BYTES]);
                let mut secret_key = SecretKey([0; SECRET_KEY_BYTES]);
                check(low_level::keypair_derand(
                    &mut public_key.0,
                    &mut secret_key.0,
                    coins,
                ))?;
                Ok((public_key, secret_key))
            }

            /// Deterministically encapsulates from 32 uniformly random bytes.
            ///
            /// # Security
            ///
            /// `coins` must be 32 fresh, uniformly random bytes from a
            /// cryptographically secure source, used for this one
            /// encapsulation only. The shared secret is a function of `coins`
            /// and the public key: anyone who knows the coins can compute it,
            /// and reusing coins for two public keys lets either key holder
            /// compute the other's shared secret.
            #[cfg(feature = "encapsulate")]
            pub fn enc_derand(
                public_key: &PublicKey,
                coins: &[u8; ENCAPSULATION_COINS_BYTES],
            ) -> Result<(Ciphertext, SharedSecret), Error> {
                let mut ciphertext = Ciphertext([0; CIPHERTEXT_BYTES]);
                let mut shared_secret = SharedSecret([0; SHARED_SECRET_BYTES]);
                check(low_level::enc_derand(
                    &mut ciphertext.0,
                    &mut shared_secret.0,
                    public_key.as_bytes(),
                    coins,
                ))?;
                Ok((ciphertext, shared_secret))
            }

            /// Decapsulates a ciphertext.
            ///
            /// Every correctly sized ciphertext is accepted. ML-KEM uses
            /// implicit rejection for malformed ciphertexts.
            #[cfg(feature = "decapsulate")]
            pub fn dec(
                ciphertext: &Ciphertext,
                secret_key: &SecretKey,
            ) -> Result<SharedSecret, Error> {
                let mut shared_secret = SharedSecret([0; SHARED_SECRET_BYTES]);
                check(low_level::dec(
                    &mut shared_secret.0,
                    ciphertext.as_bytes(),
                    secret_key.as_bytes(),
                ))?;
                Ok(shared_secret)
            }
        }
    };
}

#[cfg(feature = "mlkem512")]
define_level!(mlkem512);

#[cfg(feature = "mlkem768")]
define_level!(mlkem768);

#[cfg(feature = "mlkem1024")]
define_level!(mlkem1024);
