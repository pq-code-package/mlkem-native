// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! The sender side alone: check and import a public key, then encapsulate
//! to it. The crate builds no key generation or decapsulation code.

use mlkem_native::{mlkem1024, Error};
use zeroize::Zeroizing;

// The test vectors of the mlkem-native C tests, for a public key: this
// build cannot generate keys.
#[allow(dead_code)]
mod test_vectors {
    include!("../../../mlkem-native/tests/data/test_vectors.rs");
}

fn main() -> Result<(), Error> {
    // The receiver's encoded public key, here the test vector's. Import it
    // and check it as FIPS 203 requires.
    let public_key = mlkem1024::PublicKey::try_from(&test_vectors::mlkem1024::PK[..])?;
    mlkem1024::validate_public_key(&public_key)?;

    // Encapsulate to it with fresh coins. They give the shared secret, so
    // `Zeroizing` clears them when they go out of scope.
    let mut coins = Zeroizing::new([0; mlkem1024::ENCAPSULATION_COINS_BYTES]);
    getrandom::fill(&mut *coins).expect("no random numbers");

    let (ciphertext, shared_secret) = mlkem1024::encapsulate_derand(&public_key, &coins)?;

    // Send the encoded ciphertext to the receiver; keep the shared secret.
    println!(
        "ML-KEM-1024 encapsulation: {}-byte ciphertext, {}-byte shared secret",
        ciphertext.as_bytes().len(),
        shared_secret.as_bytes().len()
    );
    Ok(())
}
