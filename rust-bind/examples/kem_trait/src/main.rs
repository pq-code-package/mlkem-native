// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! ML-KEM-768 behind the traits of the [`kem`] crate, built on the safe API
//! of `mlkem-native`, so that code written against those traits can use
//! mlkem-native.
//!
//! The traits take their randomness from a random number generator (RNG);
//! the safe API takes coins. The implementation draws the coins from the RNG
//! into `Zeroizing`, which clears them when they go out of scope. A
//! decapsulation key is derived from a 64-byte seed, the coins of
//! `keypair_derand`, and an encapsulation key is checked when it is imported.
//! Neither key can be invalid afterwards, so encapsulation and decapsulation
//! do not fail.

use hybrid_array::sizes::{U1088, U1184, U32, U64};
use kem::common::rand_core::{CryptoRng, TryCryptoRng};
use kem::{
    Ciphertext, Decapsulate, Decapsulator, Encapsulate, FromSeed, Generate, InvalidKey, Kem, Key,
    KeyExport, KeyInit, KeySizeUser, SharedKey, TryKeyInit,
};
use mlkem_native::mlkem768;
use zeroize::Zeroizing;

// The test vectors of the mlkem-native C tests, to check the key pair
// derived from a seed. Only `KEYPAIR_COINS` and `mlkem768::PK` are used
// here.
#[allow(dead_code)]
mod test_vectors {
    include!("../../../mlkem-native/tests/data/test_vectors.rs");
}

/// ML-KEM-768, as a [`Kem`].
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct MlKem768;

impl Kem for MlKem768 {
    type DecapsulationKey = DecapsulationKey;
    type EncapsulationKey = EncapsulationKey;
    type SharedKeySize = U32;
    type CiphertextSize = U1088;
}

/// An ML-KEM-768 encapsulation key (public key) that passed the modulus
/// check of FIPS 203.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EncapsulationKey(mlkem768::PublicKey);

impl KeySizeUser for EncapsulationKey {
    type KeySize = U1184;
}

impl TryKeyInit for EncapsulationKey {
    /// Imports an encoded public key, failing if it does not pass the
    /// modulus check.
    fn new(key: &Key<Self>) -> Result<Self, InvalidKey> {
        let public_key = mlkem768::PublicKey::from_bytes(key.0);
        mlkem768::validate_public_key(&public_key).map_err(|_| InvalidKey)?;
        Ok(Self(public_key))
    }
}

impl KeyExport for EncapsulationKey {
    fn to_bytes(&self) -> Key<Self> {
        (*self.0.as_bytes()).into()
    }
}

impl Encapsulate for EncapsulationKey {
    type Kem = MlKem768;

    fn encapsulate_with_rng<R: CryptoRng + ?Sized>(
        &self,
        rng: &mut R,
    ) -> (Ciphertext<MlKem768>, SharedKey<MlKem768>) {
        let mut coins = Zeroizing::new([0; mlkem768::ENCAPSULATION_COINS_BYTES]);
        rng.fill_bytes(&mut *coins);

        let (ciphertext, shared_secret) = mlkem768::encapsulate_derand(&self.0, &coins)
            .expect("the public key passed the modulus check on import");
        // `SharedKey` is a plain array, which is not zeroized on drop.
        (
            (*ciphertext.as_bytes()).into(),
            (*shared_secret.as_bytes()).into(),
        )
    }
}

/// An ML-KEM-768 decapsulation key (secret key), with its encapsulation key.
pub struct DecapsulationKey {
    secret_key: mlkem768::SecretKey,
    encapsulation_key: EncapsulationKey,
}

impl KeySizeUser for DecapsulationKey {
    type KeySize = U64;
}

impl KeyInit for DecapsulationKey {
    /// Derives the key pair from a 64-byte seed, the seed (d, z) of FIPS 203.
    /// This also makes `MlKem768::from_seed` available, through
    /// [`FromSeed`].
    fn new(seed: &Key<Self>) -> Self {
        let (public_key, secret_key) = mlkem768::keypair_derand(&seed.0)
            .expect("keypair_derand fails only if an allocation fails");
        Self {
            secret_key,
            encapsulation_key: EncapsulationKey(public_key),
        }
    }
}

impl Generate for DecapsulationKey {
    fn try_generate_from_rng<R: TryCryptoRng + ?Sized>(rng: &mut R) -> Result<Self, R::Error> {
        let mut seed = Zeroizing::new(Key::<Self>::default());
        rng.try_fill_bytes(&mut seed)?;

        Ok(Self::new(&seed))
    }
}

impl Decapsulator for DecapsulationKey {
    type Kem = MlKem768;

    fn encapsulation_key(&self) -> &EncapsulationKey {
        &self.encapsulation_key
    }
}

impl Decapsulate for DecapsulationKey {
    fn decapsulate(&self, ciphertext: &Ciphertext<MlKem768>) -> SharedKey<MlKem768> {
        let ciphertext = mlkem768::Ciphertext::from_bytes(ciphertext.0);
        let shared_secret = mlkem768::decapsulate(&self.secret_key, &ciphertext)
            .expect("a secret key from keypair_derand passes the hash check");
        (*shared_secret.as_bytes()).into()
    }
}

fn main() {
    // Receiver: generate a key pair with the operating system's RNG and
    // publish the encoded encapsulation key.
    let (decapsulation_key, encapsulation_key) = MlKem768::generate_keypair();
    let encoded_encapsulation_key = encapsulation_key.to_bytes();

    // Sender: import and check the encapsulation key, and encapsulate a
    // fresh shared key to it.
    let encapsulation_key = EncapsulationKey::new_from_slice(&encoded_encapsulation_key)
        .expect("a valid encapsulation key");
    let (ciphertext, sender_key) = encapsulation_key.encapsulate();

    // Receiver: decapsulate the ciphertext.
    let receiver_key = decapsulation_key.decapsulate(&ciphertext);
    assert_eq!(sender_key, receiver_key);

    // A seed determines the key pair: the seed of the test vectors gives
    // their public key.
    let (_, encapsulation_key) = MlKem768::from_seed(&test_vectors::KEYPAIR_COINS.into());
    assert_eq!(
        encapsulation_key.to_bytes().as_slice(),
        &test_vectors::mlkem768::PK[..]
    );

    // An encapsulation key with a coefficient of q or more fails the import.
    let invalid = [0xff; mlkem768::PUBLIC_KEY_BYTES];
    assert!(EncapsulationKey::new_from_slice(&invalid).is_err());

    println!("ML-KEM-768 through the kem traits: OK");
}
