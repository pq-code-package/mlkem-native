// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! All three parameter sets in one program, with every operation. Each has
//! its own module with the same API.

use mlkem_native::{mlkem1024, mlkem512, mlkem768, Error};

// The same calls for each parameter set.
macro_rules! round_trip {
    ($level:ident) => {{
        // Receiver: generate a key pair from fresh coins and publish the
        // encoded public key.
        let mut keypair_coins = [0; $level::KEYPAIR_COINS_BYTES];
        getrandom::fill(&mut keypair_coins).expect("no random numbers");
        let (public_key, secret_key) = $level::keypair_derand(&keypair_coins)?;
        let encoded_public_key = *public_key.as_bytes();

        // Sender: import and check the public key, then encapsulate to it with
        // fresh coins.
        let public_key = $level::PublicKey::try_from(&encoded_public_key[..])?;
        $level::validate_public_key(&public_key)?;
        let mut encapsulation_coins = [0; $level::ENCAPSULATION_COINS_BYTES];
        getrandom::fill(&mut encapsulation_coins).expect("no random numbers");
        let (ciphertext, sender_secret) =
            $level::encapsulate_derand(&public_key, &encapsulation_coins)?;
        let encoded_ciphertext = *ciphertext.as_bytes();

        // Receiver: check the secret key, import the ciphertext and decapsulate.
        $level::validate_secret_key(&secret_key)?;
        let ciphertext = $level::Ciphertext::try_from(&encoded_ciphertext[..])?;
        let receiver_secret = $level::decapsulate(&secret_key, &ciphertext)?;

        assert_eq!(sender_secret.as_bytes(), receiver_secret.as_bytes());
    }};
}

fn main() -> Result<(), Error> {
    round_trip!(mlkem512);
    round_trip!(mlkem768);
    round_trip!(mlkem1024);
    println!("ML-KEM-512, -768 and -1024: the shared secrets match");
    Ok(())
}
