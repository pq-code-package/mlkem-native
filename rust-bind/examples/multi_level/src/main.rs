// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! All three parameter sets in one program, with every operation. Each has
//! its own module with the same API.

use mlkem_native::{mlkem1024, mlkem512, mlkem768, Error};
use zeroize::Zeroizing;

fn round_trip_512() -> Result<(), Error> {
    // Receiver: generate a key pair from fresh coins and publish the encoded
    // public key. The coins give the secret key, so `Zeroizing` clears them
    // when they go out of scope.
    let mut keypair_coins = Zeroizing::new([0; mlkem512::KEYPAIR_COINS_BYTES]);
    getrandom::fill(&mut *keypair_coins).expect("no random numbers");

    let (public_key, secret_key) = mlkem512::keypair_derand(&keypair_coins)?;
    let encoded_public_key = *public_key.as_bytes();

    // Sender: import and check the public key, then encapsulate to it with
    // fresh coins, which give the shared secret and are cleared as well.
    let public_key = mlkem512::PublicKey::try_from(&encoded_public_key[..])?;
    mlkem512::validate_public_key(&public_key)?;
    let mut encapsulation_coins = Zeroizing::new([0; mlkem512::ENCAPSULATION_COINS_BYTES]);
    getrandom::fill(&mut *encapsulation_coins).expect("no random numbers");

    let (ciphertext, sender_secret) =
        mlkem512::encapsulate_derand(&public_key, &encapsulation_coins)?;
    let encoded_ciphertext = *ciphertext.as_bytes();

    // Receiver: check the secret key, import the ciphertext and decapsulate.
    mlkem512::validate_secret_key(&secret_key)?;
    let ciphertext = mlkem512::Ciphertext::try_from(&encoded_ciphertext[..])?;
    let receiver_secret = mlkem512::decapsulate(&secret_key, &ciphertext)?;

    assert_eq!(sender_secret.as_bytes(), receiver_secret.as_bytes());
    Ok(())
}

/// The calls of `round_trip_512`, with `mlkem768`.
fn round_trip_768() -> Result<(), Error> {
    let mut keypair_coins = Zeroizing::new([0; mlkem768::KEYPAIR_COINS_BYTES]);
    getrandom::fill(&mut *keypair_coins).expect("no random numbers");

    let (public_key, secret_key) = mlkem768::keypair_derand(&keypair_coins)?;
    let encoded_public_key = *public_key.as_bytes();

    let public_key = mlkem768::PublicKey::try_from(&encoded_public_key[..])?;
    mlkem768::validate_public_key(&public_key)?;
    let mut encapsulation_coins = Zeroizing::new([0; mlkem768::ENCAPSULATION_COINS_BYTES]);
    getrandom::fill(&mut *encapsulation_coins).expect("no random numbers");

    let (ciphertext, sender_secret) =
        mlkem768::encapsulate_derand(&public_key, &encapsulation_coins)?;
    let encoded_ciphertext = *ciphertext.as_bytes();

    mlkem768::validate_secret_key(&secret_key)?;
    let ciphertext = mlkem768::Ciphertext::try_from(&encoded_ciphertext[..])?;
    let receiver_secret = mlkem768::decapsulate(&secret_key, &ciphertext)?;

    assert_eq!(sender_secret.as_bytes(), receiver_secret.as_bytes());
    Ok(())
}

/// The calls of `round_trip_512`, with `mlkem1024`.
fn round_trip_1024() -> Result<(), Error> {
    let mut keypair_coins = Zeroizing::new([0; mlkem1024::KEYPAIR_COINS_BYTES]);
    getrandom::fill(&mut *keypair_coins).expect("no random numbers");

    let (public_key, secret_key) = mlkem1024::keypair_derand(&keypair_coins)?;
    let encoded_public_key = *public_key.as_bytes();

    let public_key = mlkem1024::PublicKey::try_from(&encoded_public_key[..])?;
    mlkem1024::validate_public_key(&public_key)?;
    let mut encapsulation_coins = Zeroizing::new([0; mlkem1024::ENCAPSULATION_COINS_BYTES]);
    getrandom::fill(&mut *encapsulation_coins).expect("no random numbers");

    let (ciphertext, sender_secret) =
        mlkem1024::encapsulate_derand(&public_key, &encapsulation_coins)?;
    let encoded_ciphertext = *ciphertext.as_bytes();

    mlkem1024::validate_secret_key(&secret_key)?;
    let ciphertext = mlkem1024::Ciphertext::try_from(&encoded_ciphertext[..])?;
    let receiver_secret = mlkem1024::decapsulate(&secret_key, &ciphertext)?;

    assert_eq!(sender_secret.as_bytes(), receiver_secret.as_bytes());
    Ok(())
}

fn main() -> Result<(), Error> {
    round_trip_512()?;
    round_trip_768()?;
    round_trip_1024()?;
    println!("ML-KEM-512, -768 and -1024: the shared secrets match");
    Ok(())
}
