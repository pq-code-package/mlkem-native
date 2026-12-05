// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! The sender side alone: check and import a public key, then encapsulate
//! to it. The crate builds no key generation or decapsulation code.

use mlkem_native::{mlkem1024, Error};

// The C test vectors, so that the example can check its results. A real
// application draws the coins from a cryptographically secure random number
// generator instead.
#[allow(dead_code)]
mod test_vectors {
    include!("../../../mlkem-native/tests/data/test_vectors.rs");
}

fn main() -> Result<(), Error> {
    use test_vectors::mlkem1024 as expected;

    // The receiver's encoded public key. `check_pk` and `from_bytes` both
    // reject invalid keys.
    let encoded_public_key: [u8; mlkem1024::PUBLIC_KEY_BYTES] = expected::PK;
    mlkem1024::check_pk(&encoded_public_key)?;
    let public_key = mlkem1024::PublicKey::from_bytes(encoded_public_key)?;
    assert_eq!(public_key.as_bytes(), &expected::PK);

    let (ciphertext, shared_secret) =
        mlkem1024::enc_derand(&public_key, &test_vectors::ENCAPSULATION_COINS)?;

    // Send the encoded ciphertext to the receiver; keep the shared secret.
    let encoded_ciphertext: [u8; mlkem1024::CIPHERTEXT_BYTES] = *ciphertext.as_bytes();
    assert_eq!(encoded_ciphertext, expected::CT);
    assert_eq!(shared_secret.as_bytes(), &expected::SS);
    assert_eq!(
        shared_secret.as_bytes().len(),
        mlkem1024::SHARED_SECRET_BYTES
    );

    // A ciphertext can be rebuilt from its encoding.
    let ciphertext = mlkem1024::Ciphertext::from_bytes(encoded_ciphertext);
    assert_eq!(ciphertext.as_bytes(), &expected::CT);

    println!("ML-KEM-1024 encapsulation: all results match the test vectors");
    Ok(())
}
