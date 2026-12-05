// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! The receiver side alone: check and import a stored secret key, then
//! decapsulate a ciphertext. The crate builds no key generation or
//! encapsulation code.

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

    // The stored secret key. `check_sk` and `from_bytes` both reject
    // invalid keys.
    let stored_secret_key: [u8; mlkem1024::SECRET_KEY_BYTES] = expected::SK;
    mlkem1024::check_sk(&stored_secret_key)?;
    let secret_key = mlkem1024::SecretKey::from_bytes(stored_secret_key)?;
    assert_eq!(secret_key.as_bytes(), &expected::SK);

    // The encoded ciphertext from the sender. Every correctly sized
    // ciphertext is accepted: a malformed one yields an unrelated shared
    // secret.
    let encoded_ciphertext: [u8; mlkem1024::CIPHERTEXT_BYTES] = expected::CT;
    let ciphertext = mlkem1024::Ciphertext::from_bytes(encoded_ciphertext);
    assert_eq!(ciphertext.as_bytes(), &expected::CT);

    let shared_secret = mlkem1024::dec(&ciphertext, &secret_key)?;
    assert_eq!(shared_secret.as_bytes(), &expected::SS);
    assert_eq!(
        shared_secret.as_bytes().len(),
        mlkem1024::SHARED_SECRET_BYTES
    );

    println!("ML-KEM-1024 decapsulation: all results match the test vectors");
    Ok(())
}
