// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! ML-KEM-1024 alone, with every operation. The crate builds no code for
//! the other parameter sets.

use mlkem_native::{mlkem1024, Error};
use zeroize::Zeroizing;

fn main() -> Result<(), Error> {
    // The receiver generates a key pair and publishes the encoded public key.
    let mut keypair_coins = Zeroizing::new([0; mlkem1024::KEYPAIR_COINS_BYTES]);
    getrandom::fill(&mut *keypair_coins).expect("no random numbers");

    let mut public_key = mlkem1024::PublicKey::uninit();

    let mut secret_key = mlkem1024::SecretKey::uninit();

    mlkem1024::keypair_derand(&keypair_coins, &mut public_key, &mut secret_key)?;
    let mut encoded_public_key = [0; mlkem1024::PUBLIC_KEY_BYTES];
    public_key.export(&mut encoded_public_key);

    // The sender imports the public key, validates it, and encapsulates to it.
    let mut public_key = mlkem1024::PublicKey::uninit();
    public_key.import(&encoded_public_key)?;
    mlkem1024::validate_public_key(&public_key)?;
    let mut encapsulation_coins = Zeroizing::new([0; mlkem1024::ENCAPSULATION_COINS_BYTES]);
    getrandom::fill(&mut *encapsulation_coins).expect("no random numbers");

    let mut ciphertext = mlkem1024::Ciphertext::uninit();

    let mut sender_secret = mlkem1024::SharedSecret::uninit();

    mlkem1024::encapsulate_derand(
        &public_key,
        &encapsulation_coins,
        &mut ciphertext,
        &mut sender_secret,
    )?;
    let encoded_ciphertext = *ciphertext.as_bytes();

    // Receiver: check the secret key, import the ciphertext and decapsulate.
    mlkem1024::validate_secret_key(&secret_key)?;
    let ciphertext = mlkem1024::Ciphertext::try_from(&encoded_ciphertext[..])?;
    let mut receiver_secret = mlkem1024::SharedSecret::uninit();
    mlkem1024::decapsulate(&secret_key, &ciphertext, &mut receiver_secret)?;

    assert_eq!(sender_secret.as_bytes(), receiver_secret.as_bytes());
    println!("ML-KEM-1024: the shared secrets match");
    Ok(())
}
