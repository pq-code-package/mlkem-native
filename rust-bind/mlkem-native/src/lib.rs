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

use core::fmt;

// All calls into C are in `low_level`, the only module that uses `unsafe`.
#[allow(unsafe_code)]
mod low_level;

/// Why a function of this crate failed: a slice of the wrong length, a key
/// that fails a check of FIPS 203, or an error code of the C library.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum Error {
    /// A slice passed to `try_from` has the wrong length for the type.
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

fn map_error(code: i32) -> Error {
    match code {
        mlkem_native_sys::MLK_ERR_INVALID_PK => Error::InvalidPublicKey,
        mlkem_native_sys::MLK_ERR_INVALID_SK => Error::InvalidSecretKey,
        mlkem_native_sys::MLK_ERR_OUT_OF_MEMORY => Error::OutOfMemory,
        other => Error::NativeFailure(other),
    }
}

/// `Ok(())` for the mlkem-native success code, the matching error otherwise.
fn check(code: i32) -> Result<(), Error> {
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

            /// Size in bytes of an encoded public key.
            pub const PUBLIC_KEY_BYTES: usize = mlkem_native_sys::$module::PUBLIC_KEY_BYTES;
            /// Size in bytes of an encoded secret key.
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

            /// An encoded ML-KEM public key.
            #[derive(Clone, Eq, Hash, PartialEq)]
            pub struct PublicKey([u8; PUBLIC_KEY_BYTES]);

            impl PublicKey {
                /// An all-zero public key, as a slot for `keypair_derand_into`
                /// to fill. It is not a usable key: it passes
                /// `validate_public_key`, but encapsulating to it reveals the
                /// shared secret.
                pub const fn zeroed() -> Self {
                    Self([0; PUBLIC_KEY_BYTES])
                }

                /// Imports an encoded public key without checking it.
                /// `validate_public_key` runs the check that FIPS 203
                /// requires, and `encapsulate_derand` runs it as well.
                pub const fn from_bytes(bytes: [u8; PUBLIC_KEY_BYTES]) -> Self {
                    Self(bytes)
                }

                /// Borrows the encoded public-key bytes.
                pub const fn as_bytes(&self) -> &[u8; PUBLIC_KEY_BYTES] {
                    &self.0
                }
            }

            /// Imports an encoded public key from a slice, without checking it.
            impl TryFrom<&[u8]> for PublicKey {
                type Error = Error;

                fn try_from(bytes: &[u8]) -> Result<Self, Error> {
                    let bytes = <[u8; PUBLIC_KEY_BYTES]>::try_from(bytes)
                        .map_err(|_| Error::InvalidLength)?;
                    Ok(Self(bytes))
                }
            }

            impl fmt::Debug for PublicKey {
                fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                    formatter.write_str("PublicKey(..)")
                }
            }

            /// An encoded ML-KEM secret key, zeroized when dropped.
            pub struct SecretKey([u8; SECRET_KEY_BYTES]);

            impl SecretKey {
                /// An all-zero secret key, as a slot for `keypair_derand_into`
                /// to fill. It is not a usable key and fails
                /// `validate_secret_key`.
                pub const fn zeroed() -> Self {
                    Self([0; SECRET_KEY_BYTES])
                }

                /// Imports an encoded secret key without checking it.
                /// `validate_secret_key` runs the check that FIPS 203
                /// requires, and `decapsulate` runs it as well.
                ///
                /// The caller's `bytes` are a copy that this type's drop-time
                /// zeroization does not cover.
                pub const fn from_bytes(bytes: [u8; SECRET_KEY_BYTES]) -> Self {
                    Self(bytes)
                }

                /// Borrows the encoded secret-key bytes.
                ///
                /// Copies made by the caller are not covered by this type's
                /// drop-time zeroization.
                pub const fn as_bytes(&self) -> &[u8; SECRET_KEY_BYTES] {
                    &self.0
                }

                /// Imports an encoded secret key from a slice into `self`,
                /// for example from `zeroed()`, without checking it. Unlike
                /// `try_from`, which returns the key, this leaves no moved
                /// copy of the key on the stack.
                ///
                /// # Errors
                ///
                /// [`Error::InvalidLength`] if `bytes` is not
                /// `SECRET_KEY_BYTES` long. `self` is then unchanged.
                pub fn copy_from_slice(&mut self, bytes: &[u8]) -> Result<(), Error> {
                    if bytes.len() != SECRET_KEY_BYTES {
                        return Err(Error::InvalidLength);
                    }
                    self.0.copy_from_slice(bytes);
                    Ok(())
                }
            }

            /// Imports an encoded secret key from a slice, without checking it.
            /// Returning the key moves it, and the compiler may leave copies
            /// of it on the stack that are not zeroized;
            /// [`SecretKey::copy_from_slice`] imports into a key the caller
            /// owns instead.
            impl TryFrom<&[u8]> for SecretKey {
                type Error = Error;

                fn try_from(bytes: &[u8]) -> Result<Self, Error> {
                    let mut secret_key = Self::zeroed();
                    secret_key.copy_from_slice(bytes)?;
                    Ok(secret_key)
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
                /// An all-zero ciphertext, as a slot for
                /// `encapsulate_derand_into` to fill.
                pub const fn zeroed() -> Self {
                    Self([0; CIPHERTEXT_BYTES])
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
                /// An all-zero value, as a slot for `encapsulate_derand_into`
                /// and `decapsulate_into` to fill. It is not the shared secret
                /// of any ciphertext.
                pub const fn zeroed() -> Self {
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
            /// [`Error::InvalidPublicKey`] if a coefficient is out of range.
            #[cfg(feature = "encapsulate")]
            pub fn validate_public_key(public_key: &PublicKey) -> Result<(), Error> {
                check(low_level::check_pk(public_key.as_bytes()))
            }

            /// Runs the hash check of FIPS 203, Section 7.3: the hash of the
            /// public key embedded in the secret key must match the hash
            /// stored next to it. This does not check that the rest of the
            /// secret key belongs to that public key.
            ///
            /// # Errors
            ///
            /// [`Error::InvalidSecretKey`] if the hashes differ.
            #[cfg(feature = "decapsulate")]
            pub fn validate_secret_key(secret_key: &SecretKey) -> Result<(), Error> {
                check(low_level::check_sk(secret_key.as_bytes()))
            }

            /// Generates a key pair from 64 uniformly random bytes.
            ///
            /// # Security
            ///
            /// `coins` must be 64 fresh, uniformly random bytes from a
            /// cryptographically secure source. The key pair is a function of
            /// `coins`: the same coins always give the same keys, so anyone
            /// who knows or can guess them has the secret key. Never reuse
            /// coins or derive them from other key material, and clear them
            /// after the call, for example with `zeroize`.
            ///
            /// This does not run the pairwise consistency test (PCT) that
            /// FIPS 140-3 asks for after key generation. To run it, encapsulate
            /// to the new public key with fresh coins, decapsulate with the new
            /// secret key, and check that the two shared secrets match. This
            /// needs the `encapsulate` and `decapsulate` features.
            ///
            /// Returning the keys moves them, and the compiler may leave
            /// copies of the secret key on the stack that are not zeroized.
            /// [`keypair_derand_into`] writes into keys the caller owns
            /// instead.
            ///
            /// # Errors
            ///
            /// [`Error::OutOfMemory`] if a native allocation fails, which does
            /// not occur at present.
            #[cfg(feature = "keygen")]
            pub fn keypair_derand(
                coins: &[u8; KEYPAIR_COINS_BYTES],
            ) -> Result<(PublicKey, SecretKey), Error> {
                // On failure, `secret_key` is zeroized when it is dropped.
                let mut public_key = PublicKey::zeroed();
                let mut secret_key = SecretKey::zeroed();
                keypair_derand_into(coins, &mut public_key, &mut secret_key)?;
                Ok((public_key, secret_key))
            }

            /// [`keypair_derand`], writing the keys into `public_key` and
            /// `secret_key`, for example from `zeroed()`, rather than
            /// returning them. On error, both are zeroized.
            ///
            /// # Security
            ///
            /// As for [`keypair_derand`].
            ///
            /// # Errors
            ///
            /// As for [`keypair_derand`].
            #[cfg(feature = "keygen")]
            pub fn keypair_derand_into(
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

            /// Encapsulates a fresh shared secret to `public_key`, from 32
            /// uniformly random bytes.
            ///
            /// # Security
            ///
            /// `coins` must be 32 fresh, uniformly random bytes from a
            /// cryptographically secure source, used for this one
            /// encapsulation only. The shared secret is a function of `coins`
            /// and the public key: anyone who knows the coins can compute it,
            /// and reusing coins for two public keys lets either key holder
            /// compute the other's shared secret. Clear them after the call,
            /// for example with `zeroize`.
            ///
            /// Returning the shared secret moves it, and the compiler may
            /// leave copies of it on the stack that are not zeroized.
            /// [`encapsulate_derand_into`] writes into a shared secret the
            /// caller owns instead.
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
            ) -> Result<(Ciphertext, SharedSecret), Error> {
                let mut ciphertext = Ciphertext::zeroed();
                let mut shared_secret = SharedSecret::zeroed();
                encapsulate_derand_into(public_key, coins, &mut ciphertext, &mut shared_secret)?;
                Ok((ciphertext, shared_secret))
            }

            /// [`encapsulate_derand`], writing the results into `ciphertext`
            /// and `shared_secret`, for example from `zeroed()`, rather than
            /// returning them. On error, both are zeroized.
            ///
            /// # Security
            ///
            /// As for [`encapsulate_derand`].
            ///
            /// # Errors
            ///
            /// As for [`encapsulate_derand`].
            #[cfg(feature = "encapsulate")]
            pub fn encapsulate_derand_into(
                public_key: &PublicKey,
                coins: &[u8; ENCAPSULATION_COINS_BYTES],
                ciphertext: &mut Ciphertext,
                shared_secret: &mut SharedSecret,
            ) -> Result<(), Error> {
                let result = check(low_level::enc_derand(
                    &mut ciphertext.0,
                    &mut shared_secret.0,
                    public_key.as_bytes(),
                    coins,
                ));
                if result.is_err() {
                    ciphertext.0.zeroize();
                    shared_secret.0.zeroize();
                }
                result
            }

            /// Decapsulates `ciphertext` with `secret_key`.
            ///
            /// Every ciphertext is accepted: for a malformed one, ML-KEM's
            /// implicit rejection returns an unrelated shared secret instead
            /// of an error.
            ///
            /// Returning the shared secret moves it, and the compiler may
            /// leave copies of it on the stack that are not zeroized.
            /// [`decapsulate_into`] writes into a shared secret the caller
            /// owns instead.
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
            ) -> Result<SharedSecret, Error> {
                let mut shared_secret = SharedSecret::zeroed();
                decapsulate_into(secret_key, ciphertext, &mut shared_secret)?;
                Ok(shared_secret)
            }

            /// [`decapsulate`], writing the shared secret into
            /// `shared_secret`, for example from `zeroed()`, rather than
            /// returning it. On error, it is zeroized.
            ///
            /// # Errors
            ///
            /// As for [`decapsulate`].
            #[cfg(feature = "decapsulate")]
            pub fn decapsulate_into(
                secret_key: &SecretKey,
                ciphertext: &Ciphertext,
                shared_secret: &mut SharedSecret,
            ) -> Result<(), Error> {
                let result = check(low_level::dec(
                    &mut shared_secret.0,
                    ciphertext.as_bytes(),
                    secret_key.as_bytes(),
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
