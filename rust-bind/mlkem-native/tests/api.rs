// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The same tests for every parameter set, each enabled with the operations
// it needs. scripts/check-configs also runs them with one operation at a
// time.

#![cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]

#[allow(dead_code)]
mod test_vectors {
    include!("data/test_vectors.rs");
}

macro_rules! test_level {
    ($feature:literal, $level:ident) => {
        #[cfg(feature = $feature)]
        mod $level {
            #[allow(unused_imports)]
            use super::test_vectors::$level as expected;
            #[allow(unused_imports)]
            use mlkem_native::{$level, Error};

            #[cfg(all(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
            #[test]
            fn roundtrip() {
                let keypair_coins = [0x42; $level::KEYPAIR_COINS_BYTES];
                let encapsulation_coins = [0x24; $level::ENCAPSULATION_COINS_BYTES];
                let (public_key, secret_key) = $level::keypair_derand(&keypair_coins).unwrap();

                $level::validate_public_key(&public_key).unwrap();
                $level::validate_secret_key(&secret_key).unwrap();

                let (ciphertext, sender_secret) =
                    $level::encapsulate_derand(&public_key, &encapsulation_coins).unwrap();
                let receiver_secret = $level::decapsulate(&secret_key, &ciphertext).unwrap();

                assert_eq!(sender_secret.as_bytes(), receiver_secret.as_bytes());
            }

            // Each operation on its own gives the C test vectors, so these
            // tests hold for any set of enabled operations.

            #[cfg(feature = "keygen")]
            #[test]
            fn keygen_matches_test_vectors() {
                let (public_key, secret_key) =
                    $level::keypair_derand(&super::test_vectors::KEYPAIR_COINS).unwrap();
                assert_eq!(public_key.as_bytes(), &expected::PK);
                assert_eq!(secret_key.as_bytes(), &expected::SK);
            }

            #[cfg(feature = "encapsulate")]
            #[test]
            fn encapsulation_matches_test_vectors() {
                let public_key = $level::PublicKey::from_bytes(expected::PK);
                $level::validate_public_key(&public_key).unwrap();
                assert_eq!(public_key.as_bytes(), &expected::PK);

                let (ciphertext, shared_secret) = $level::encapsulate_derand(
                    &public_key,
                    &super::test_vectors::ENCAPSULATION_COINS,
                )
                .unwrap();
                assert_eq!(ciphertext.as_bytes(), &expected::CT);
                assert_eq!(shared_secret.as_bytes(), &expected::SS);
            }

            #[cfg(feature = "decapsulate")]
            #[test]
            fn decapsulation_matches_test_vectors() {
                let secret_key = $level::SecretKey::from_bytes(expected::SK);
                $level::validate_secret_key(&secret_key).unwrap();
                assert_eq!(secret_key.as_bytes(), &expected::SK);

                let ciphertext = $level::Ciphertext::from_bytes(expected::CT);
                let shared_secret = $level::decapsulate(&secret_key, &ciphertext).unwrap();
                assert_eq!(shared_secret.as_bytes(), &expected::SS);
            }

            #[test]
            fn imports_from_slices_check_the_length() {
                assert_eq!(
                    $level::PublicKey::try_from(&expected::PK[..])
                        .unwrap()
                        .as_bytes(),
                    &expected::PK
                );
                assert_eq!(
                    $level::SecretKey::try_from(&expected::SK[..])
                        .unwrap()
                        .as_bytes(),
                    &expected::SK
                );
                assert_eq!(
                    $level::Ciphertext::try_from(&expected::CT[..])
                        .unwrap()
                        .as_bytes(),
                    &expected::CT
                );
                assert!(matches!(
                    $level::PublicKey::try_from(&expected::PK[1..]),
                    Err(Error::InvalidLength)
                ));
                assert!(matches!(
                    $level::SecretKey::try_from(&expected::SK[1..]),
                    Err(Error::InvalidLength)
                ));
                assert!(matches!(
                    $level::Ciphertext::try_from(&expected::CT[1..]),
                    Err(Error::InvalidLength)
                ));
            }

            // A modified ciphertext decapsulates to the implicit-rejection key
            // SHAKE256(z || c', 32) of FIPS 203, which autogen computes with
            // Python's hashlib.
            #[cfg(feature = "decapsulate")]
            #[test]
            fn implicit_rejection() {
                let secret_key = $level::SecretKey::from_bytes(expected::SK);
                let mut ciphertext = expected::CT;
                ciphertext[0] ^= 1;

                let shared_secret =
                    $level::decapsulate(&secret_key, &$level::Ciphertext::from_bytes(ciphertext))
                        .unwrap();
                assert_eq!(shared_secret.as_bytes(), &expected::REJECTION_SS);
                assert_ne!(shared_secret.as_bytes(), &expected::SS);
            }

            // The first coefficient of the valid public key set to 0xfff, which
            // is not below q = 3329: the modulus check of FIPS 203 fails.
            #[cfg(feature = "encapsulate")]
            #[test]
            fn public_key_with_coefficient_out_of_range_is_rejected() {
                let mut public_key = expected::PK;
                public_key[0] = 0xff;
                public_key[1] |= 0x0f;

                // Import does not check the key; validation and encapsulation do.
                let public_key = $level::PublicKey::from_bytes(public_key);
                assert_eq!(
                    $level::validate_public_key(&public_key),
                    Err(Error::InvalidPublicKey)
                );
                assert!(matches!(
                    $level::encapsulate_derand(
                        &public_key,
                        &super::test_vectors::ENCAPSULATION_COINS
                    ),
                    Err(Error::InvalidPublicKey)
                ));
            }

            // The valid secret key with one byte of its embedded H(pk) flipped:
            // the hash check of FIPS 203 fails.
            #[cfg(feature = "decapsulate")]
            #[test]
            fn secret_key_with_wrong_public_key_hash_is_rejected() {
                let mut secret_key = expected::SK;
                secret_key[$level::SECRET_KEY_BYTES - 64] ^= 1;

                // Import does not check the key; validation and decapsulation do.
                let secret_key = $level::SecretKey::from_bytes(secret_key);
                assert_eq!(
                    $level::validate_secret_key(&secret_key),
                    Err(Error::InvalidSecretKey)
                );
                let ciphertext = $level::Ciphertext::from_bytes(expected::CT);
                assert!(matches!(
                    $level::decapsulate(&secret_key, &ciphertext),
                    Err(Error::InvalidSecretKey)
                ));
            }
        }
    };
}

test_level!("mlkem512", mlkem512);
test_level!("mlkem768", mlkem768);
test_level!("mlkem1024", mlkem1024);
