// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The C test vectors: the same coins give the same keys, ciphertext and
// shared secret as in test/test_vectors/.

#![cfg(all(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]

#[allow(dead_code)]
mod test_vectors {
    include!("data/test_vectors.rs");
}

macro_rules! check_level {
    ($feature:literal, $module:ident, $test:ident) => {
        #[cfg(feature = $feature)]
        #[test]
        fn $test() {
            use mlkem_native::$module;
            use test_vectors::$module as expected;

            let (public_key, secret_key) =
                $module::keypair_derand(&test_vectors::KEYPAIR_COINS).unwrap();
            let (ciphertext, sender_secret) =
                $module::enc_derand(&public_key, &test_vectors::ENCAPSULATION_COINS).unwrap();
            let receiver_secret = $module::dec(&ciphertext, &secret_key).unwrap();

            assert_eq!(public_key.as_bytes(), &expected::PK);
            assert_eq!(secret_key.as_bytes(), &expected::SK);
            assert_eq!(ciphertext.as_bytes(), &expected::CT);
            assert_eq!(sender_secret.as_bytes(), &expected::SS);
            assert_eq!(receiver_secret.as_bytes(), &expected::SS);
        }
    };
}

check_level!("mlkem512", mlkem512, mlkem512_test_vectors);
check_level!("mlkem768", mlkem768, mlkem768_test_vectors);
check_level!("mlkem1024", mlkem1024, mlkem1024_test_vectors);
