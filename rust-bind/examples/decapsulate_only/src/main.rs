// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! The receiver side alone: check and import a stored secret key, then
//! decapsulate a ciphertext. The crate builds no key generation or
//! encapsulation code.

use mlkem_native::{mlkem1024, Error};

// The test vectors of the mlkem-native C tests, so that the example can
// check its results.
#[allow(dead_code)]
mod test_vectors {
    include!("../../../mlkem-native/tests/data/test_vectors.rs");
}

fn main() -> Result<(), Error> {
    use test_vectors::mlkem1024 as expected;

    // The secret key and the ciphertext come from storage and from the
    // sender; here they are the test vector's, since this build can
    // neither generate keys nor encapsulate.

    // The stored secret key, checked as FIPS 203 requires.
    let stored_secret_key: &[u8] = &expected::SK;
    let mut secret_key = mlkem1024::SecretKey::uninit();
    secret_key.import(stored_secret_key)?;
    mlkem1024::validate_secret_key(&secret_key)?;

    // The encoded ciphertext from the sender. Every correctly sized
    // ciphertext is accepted: a malformed one yields an unrelated shared
    // secret.
    let encoded_ciphertext: [u8; mlkem1024::CIPHERTEXT_BYTES] = expected::CT;
    let ciphertext = mlkem1024::Ciphertext::from_bytes(encoded_ciphertext);

    let mut shared_secret = mlkem1024::SharedSecret::uninit();

    mlkem1024::decapsulate(&secret_key, &ciphertext, &mut shared_secret)?;
    assert_eq!(shared_secret.as_bytes(), &expected::SS);

    println!("ML-KEM-1024 decapsulation: the shared secret matches the test vector");
    Ok(())
}
