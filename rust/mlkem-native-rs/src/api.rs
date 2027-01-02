// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! The safe API of a parameter set: the same types and functions as in
//! `rust-bind/mlkem-native/`, on top of the functions in `kem.rs`. Compiled
//! once per parameter set.

use core::fmt;

#[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
use super::kem::*;
use super::params_k::*;
use crate::common::Error;
use crate::params::*;
use crate::verify::Zeroize;

/// Size in bytes of the FIPS 203 encoding of a public key.
pub const PUBLIC_KEY_BYTES: usize = MLKEM_INDCCA_PUBLICKEYBYTES;
/// Size in bytes of the FIPS 203 encoding of a secret key.
pub const SECRET_KEY_BYTES: usize = MLKEM_INDCCA_SECRETKEYBYTES;
/// Size in bytes of a ciphertext.
pub const CIPHERTEXT_BYTES: usize = MLKEM_INDCCA_CIPHERTEXTBYTES;
/// Size in bytes of a shared secret.
pub const SHARED_SECRET_BYTES: usize = MLKEM_SSBYTES;
/// Number of random bytes that `keypair_derand` takes.
pub const KEYPAIR_COINS_BYTES: usize = 2 * MLKEM_SYMBYTES;
/// Number of random bytes that `encapsulate_derand` takes.
pub const ENCAPSULATION_COINS_BYTES: usize = MLKEM_SYMBYTES;

/// An ML-KEM public key.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct PublicKey([u8; PUBLIC_KEY_BYTES]);

impl PublicKey {
    /// A placeholder for `keypair_derand` or `import` to fill. It fails the
    /// check of `validate_public_key`.
    pub const fn uninit() -> Self {
        // Every 12-bit coefficient is 4095, above the modulus 3329.
        Self([0xff; PUBLIC_KEY_BYTES])
    }

    /// Imports a public key from its FIPS 203 encoding, without checking it.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidLength`] if `bytes` is not `PUBLIC_KEY_BYTES` long.
    pub fn import(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.0 = bytes.try_into().map_err(|_| Error::InvalidLength)?;
        Ok(())
    }

    /// Exports the FIPS 203 encoding of the public key into `bytes`.
    pub fn export(&self, bytes: &mut [u8; PUBLIC_KEY_BYTES]) {
        *bytes = self.0;
    }
}

impl fmt::Debug for PublicKey {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("PublicKey(..)")
    }
}

/// An ML-KEM secret key, zeroized when dropped.
pub struct SecretKey([u8; SECRET_KEY_BYTES]);

impl SecretKey {
    /// A placeholder for `keypair_derand` or `import` to fill. It fails the
    /// check of `validate_secret_key`.
    pub const fn uninit() -> Self {
        // The stored hash differs from SHA3-256 of the embedded public key.
        Self([0xff; SECRET_KEY_BYTES])
    }

    /// Imports a secret key from its FIPS 203 encoding, without checking it.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidLength`] if `bytes` is not `SECRET_KEY_BYTES` long.
    pub fn import(&mut self, bytes: &[u8]) -> Result<(), Error> {
        if bytes.len() != SECRET_KEY_BYTES {
            return Err(Error::InvalidLength);
        }
        self.0.copy_from_slice(bytes);
        Ok(())
    }

    /// Exports the FIPS 203 encoding of the secret key into `bytes`, which
    /// the caller has to zeroize.
    pub fn export(&self, bytes: &mut [u8; SECRET_KEY_BYTES]) {
        *bytes = self.0;
    }
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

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
    pub const fn uninit() -> Self {
        Self([0xff; CIPHERTEXT_BYTES])
    }

    /// Imports an encoded ciphertext. Every encoding is accepted.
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
        bytes.try_into().map(Self).map_err(|_| Error::InvalidLength)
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
    /// A placeholder for `encapsulate_derand` or `decapsulate` to fill.
    pub const fn uninit() -> Self {
        Self([0; SHARED_SECRET_BYTES])
    }

    /// Borrows the shared-secret bytes.
    pub const fn as_bytes(&self) -> &[u8; SHARED_SECRET_BYTES] {
        &self.0
    }
}

impl Drop for SharedSecret {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl fmt::Debug for SharedSecret {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("SharedSecret([REDACTED])")
    }
}

/// Runs the modulus check of FIPS 203, Section 7.2.
///
/// # Errors
///
/// [`Error::InvalidPublicKey`] if a coefficient is out of range.
#[cfg(feature = "encapsulate")]
pub fn validate_public_key(public_key: &PublicKey) -> Result<(), Error> {
    kem_check_pk(&public_key.0)
}

/// Runs the hash check of FIPS 203, Section 7.3.
///
/// # Errors
///
/// [`Error::InvalidSecretKey`] if the hashes differ.
#[cfg(feature = "decapsulate")]
pub fn validate_secret_key(secret_key: &SecretKey) -> Result<(), Error> {
    kem_check_sk(&secret_key.0)
}

/// Generates a key pair from 64 fresh random bytes.
///
/// # Errors
///
/// Those of [`kem_keypair_derand`]. Both outputs are zeroized on error.
#[cfg(feature = "keygen")]
pub fn keypair_derand(
    coins: &[u8; KEYPAIR_COINS_BYTES],
    public_key: &mut PublicKey,
    secret_key: &mut SecretKey,
) -> Result<(), Error> {
    kem_keypair_derand(&mut public_key.0, &mut secret_key.0, coins)
}

/// Encapsulates to `public_key` with 32 fresh random bytes.
///
/// # Errors
///
/// Those of [`kem_enc_derand`]. Both outputs are zeroized on error.
#[cfg(feature = "encapsulate")]
pub fn encapsulate_derand(
    public_key: &PublicKey,
    coins: &[u8; ENCAPSULATION_COINS_BYTES],
    ciphertext: &mut Ciphertext,
    shared_secret: &mut SharedSecret,
) -> Result<(), Error> {
    let result = kem_enc_derand(
        &mut ciphertext.0,
        &mut shared_secret.0,
        &public_key.0,
        coins,
    );
    if result.is_err() {
        ciphertext.0.zeroize();
        shared_secret.0.zeroize();
    }
    result
}

/// Decapsulates `ciphertext` with `secret_key`. A malformed ciphertext gives
/// an unrelated shared secret (implicit rejection).
///
/// # Errors
///
/// Those of [`kem_dec`]. The output is zeroized on error.
#[cfg(feature = "decapsulate")]
pub fn decapsulate(
    secret_key: &SecretKey,
    ciphertext: &Ciphertext,
    shared_secret: &mut SharedSecret,
) -> Result<(), Error> {
    let result = kem_dec(&mut shared_secret.0, &ciphertext.0, &secret_key.0);
    if result.is_err() {
        shared_secret.0.zeroize();
    }
    result
}
