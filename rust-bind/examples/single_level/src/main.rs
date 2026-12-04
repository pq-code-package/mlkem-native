// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! ML-KEM-768 alone, with every operation. The crate builds no code for
//! the other parameter sets.

use mlkem_native::{mlkem768, Error};

// The C test vectors, so that the example can check its results. A real
// application draws the coins from a cryptographically secure random number
// generator instead.
#[allow(dead_code)]
mod test_vectors {
    include!("../../../mlkem-native/tests/data/test_vectors.rs");
}

fn main() -> Result<(), Error> {
    use test_vectors::mlkem768 as expected;

    // Receiver: generate a key pair and publish the encoded public key.
    let (public_key, secret_key) = mlkem768::keypair_derand(&test_vectors::KEYPAIR_COINS)?;
    let encoded_public_key: [u8; mlkem768::PUBLIC_KEY_BYTES] = *public_key.as_bytes();
    assert_eq!(encoded_public_key, expected::PK);

    // Sender: check and import the public key, then encapsulate.
    mlkem768::check_pk(&encoded_public_key)?;
    let public_key = mlkem768::PublicKey::from_bytes(encoded_public_key)?;
    let (ciphertext, sender_secret) =
        mlkem768::enc_derand(&public_key, &test_vectors::ENCAPSULATION_COINS)?;
    let encoded_ciphertext: [u8; mlkem768::CIPHERTEXT_BYTES] = *ciphertext.as_bytes();
    assert_eq!(encoded_ciphertext, expected::CT);
    assert_eq!(sender_secret.as_bytes(), &expected::SS);

    // Receiver: check and reload the stored secret key, import the ciphertext
    // and decapsulate.
    let stored_secret_key: [u8; mlkem768::SECRET_KEY_BYTES] = *secret_key.as_bytes();
    mlkem768::check_sk(&stored_secret_key)?;
    let secret_key = mlkem768::SecretKey::from_bytes(stored_secret_key)?;
    let ciphertext = mlkem768::Ciphertext::from_bytes(encoded_ciphertext);
    let receiver_secret = mlkem768::dec(&ciphertext, &secret_key)?;
    assert_eq!(receiver_secret.as_bytes(), &expected::SS);
    assert_eq!(
        receiver_secret.as_bytes().len(),
        mlkem768::SHARED_SECRET_BYTES
    );

    println!("ML-KEM-768: all results match the test vectors");
    Ok(())
}
