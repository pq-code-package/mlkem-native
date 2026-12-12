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
    let mut public_key = mlkem1024::PublicKey::uninit();
    public_key.import(&test_vectors::mlkem1024::PK)?;
    mlkem1024::validate_public_key(&public_key)?;

    let mut coins = Zeroizing::new([0; mlkem1024::ENCAPSULATION_COINS_BYTES]);
    getrandom::fill(&mut *coins).expect("no random numbers");

    let mut ciphertext = mlkem1024::Ciphertext::uninit();

    let mut shared_secret = mlkem1024::SharedSecret::uninit();

    mlkem1024::encapsulate_derand(&public_key, &coins, &mut ciphertext, &mut shared_secret)?;

    // Send the encoded ciphertext to the receiver; keep the shared secret.
    println!(
        "ML-KEM-1024 encapsulation: {}-byte ciphertext, {}-byte shared secret",
        ciphertext.as_bytes().len(),
        shared_secret.as_bytes().len()
    );
    Ok(())
}
