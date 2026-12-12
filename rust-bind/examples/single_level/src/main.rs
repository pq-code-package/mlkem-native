// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! ML-KEM-1024 alone, with every operation. The crate builds no code for
//! the other parameter sets.

use mlkem_native::{mlkem1024, Error};
use zeroize::Zeroizing;

fn main() -> Result<(), Error> {
    // Receiver: generate a key pair from fresh coins and publish the
    // encoded public key. The coins give the secret key, so `Zeroizing`
    // clears them when they go out of scope.
    let mut keypair_coins = Zeroizing::new([0; mlkem1024::KEYPAIR_COINS_BYTES]);
    getrandom::fill(&mut *keypair_coins).expect("no random numbers");

    let (public_key, secret_key) = mlkem1024::keypair_derand(&keypair_coins)?;
    let encoded_public_key = *public_key.as_bytes();

    // Sender: import and check the public key, then encapsulate to it with
    // fresh coins, which give the shared secret and are cleared as well.
    let public_key = mlkem1024::PublicKey::try_from(&encoded_public_key[..])?;
    mlkem1024::validate_public_key(&public_key)?;
    let mut encapsulation_coins = Zeroizing::new([0; mlkem1024::ENCAPSULATION_COINS_BYTES]);
    getrandom::fill(&mut *encapsulation_coins).expect("no random numbers");

    let (ciphertext, sender_secret) =
        mlkem1024::encapsulate_derand(&public_key, &encapsulation_coins)?;
    let encoded_ciphertext = *ciphertext.as_bytes();

    // Receiver: check the secret key, import the ciphertext and decapsulate.
    mlkem1024::validate_secret_key(&secret_key)?;
    let ciphertext = mlkem1024::Ciphertext::try_from(&encoded_ciphertext[..])?;
    let receiver_secret = mlkem1024::decapsulate(&secret_key, &ciphertext)?;

    assert_eq!(sender_secret.as_bytes(), receiver_secret.as_bytes());
    println!("ML-KEM-1024: the shared secrets match");
    Ok(())
}
