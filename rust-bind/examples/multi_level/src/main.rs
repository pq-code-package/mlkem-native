// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! All three parameter sets in one program, with every operation. Each has
//! its own module with the same API; code that does not depend on the
//! parameter set is built once.

use mlkem_native::{mlkem1024, mlkem512, mlkem768, Error};

// The C test vectors, so that the example can check its results. A real
// application draws the coins from a cryptographically secure random number
// generator instead.
#[allow(dead_code)]
mod test_vectors {
    include!("../../../mlkem-native/tests/data/test_vectors.rs");
}

// The same calls for each parameter set.
macro_rules! exercise {
    ($level:ident) => {{
        use test_vectors::$level as expected;

        // Receiver: generate a key pair and publish the encoded public key.
        let (public_key, secret_key) = $level::keypair_derand(&test_vectors::KEYPAIR_COINS)?;
        let encoded_public_key: [u8; $level::PUBLIC_KEY_BYTES] = *public_key.as_bytes();
        assert_eq!(encoded_public_key, expected::PK);

        // Sender: check and import the public key, then encapsulate.
        $level::check_pk(&encoded_public_key)?;
        let public_key = $level::PublicKey::from_bytes(encoded_public_key)?;
        let (ciphertext, sender_secret) =
            $level::enc_derand(&public_key, &test_vectors::ENCAPSULATION_COINS)?;
        let encoded_ciphertext: [u8; $level::CIPHERTEXT_BYTES] = *ciphertext.as_bytes();
        assert_eq!(encoded_ciphertext, expected::CT);
        assert_eq!(sender_secret.as_bytes(), &expected::SS);

        // Receiver: check and reload the stored secret key, import the ciphertext
        // and decapsulate.
        let stored_secret_key: [u8; $level::SECRET_KEY_BYTES] = *secret_key.as_bytes();
        $level::check_sk(&stored_secret_key)?;
        let secret_key = $level::SecretKey::from_bytes(stored_secret_key)?;
        let ciphertext = $level::Ciphertext::from_bytes(encoded_ciphertext);
        let receiver_secret = $level::dec(&ciphertext, &secret_key)?;
        assert_eq!(receiver_secret.as_bytes(), &expected::SS);
        assert_eq!(
            receiver_secret.as_bytes().len(),
            $level::SHARED_SECRET_BYTES
        );
    }};
}

fn main() -> Result<(), Error> {
    exercise!(mlkem512);
    exercise!(mlkem768);
    exercise!(mlkem1024);
    println!("ML-KEM-512, -768 and -1024: all results match the test vectors");
    Ok(())
}
