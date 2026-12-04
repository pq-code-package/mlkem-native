// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

#![cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]

#[allow(dead_code)]
mod test_vectors {
    include!("data/test_vectors.rs");
}

#[rustfmt::skip]
macro_rules! test_level {
    (
        $feature:literal,
        $module:ident,
        $roundtrip:ident,
        $rejection:ident
    ) => {
        #[cfg(all(
            feature = $feature,
            feature = "keygen",
            feature = "encapsulate",
            feature = "decapsulate"
        ))]
        #[test]
        fn $roundtrip() {
            use mlkem_native::$module;

            let keypair_coins = [0x42; $module::KEYPAIR_COINS_BYTES];
            let encapsulation_coins = [0x24; $module::ENCAPSULATION_COINS_BYTES];
            let (public_key, secret_key) =
                $module::keypair_derand(&keypair_coins).unwrap();

            $module::check_pk(public_key.as_bytes()).unwrap();
            $module::check_sk(secret_key.as_bytes()).unwrap();

            let (ciphertext, sender_secret) =
                $module::enc_derand(&public_key, &encapsulation_coins).unwrap();
            let receiver_secret = $module::dec(&ciphertext, &secret_key).unwrap();

            assert_eq!(sender_secret.as_bytes(), receiver_secret.as_bytes());
        }

        // A modified ciphertext decapsulates to the implicit-rejection key
        // SHAKE256(z || c', 32) of FIPS 203, which autogen computes with
        // Python's hashlib.
        #[cfg(all(feature = $feature, feature = "decapsulate"))]
        #[test]
        fn $rejection() {
            use mlkem_native::$module;
            use test_vectors::$module as expected;

            let secret_key = $module::SecretKey::from_bytes(expected::SK).unwrap();
            let mut ciphertext = expected::CT;
            ciphertext[0] ^= 1;

            let shared_secret =
                $module::dec(&$module::Ciphertext::from_bytes(ciphertext), &secret_key)
                    .unwrap();
            assert_eq!(shared_secret.as_bytes(), &expected::REJECTION_SS);
            assert_ne!(shared_secret.as_bytes(), &expected::SS);
        }
    };
}

test_level!(
    "mlkem512",
    mlkem512,
    mlkem512_roundtrip,
    mlkem512_implicit_rejection
);
test_level!(
    "mlkem768",
    mlkem768,
    mlkem768_roundtrip,
    mlkem768_implicit_rejection
);
test_level!(
    "mlkem1024",
    mlkem1024,
    mlkem1024_roundtrip,
    mlkem1024_implicit_rejection
);

#[cfg(all(feature = "mlkem1024", feature = "encapsulate"))]
#[test]
fn invalid_public_key_is_rejected() {
    use mlkem_native::{mlkem1024, Error};

    let public_key = [0xff; mlkem1024::PUBLIC_KEY_BYTES];

    assert_eq!(
        mlkem1024::check_pk(&public_key),
        Err(Error::InvalidPublicKey)
    );
    assert!(matches!(
        mlkem1024::PublicKey::from_bytes(public_key),
        Err(Error::InvalidPublicKey)
    ));
}

#[cfg(all(
    feature = "mlkem1024",
    feature = "keygen",
    feature = "encapsulate",
    feature = "decapsulate"
))]
#[test]
fn key_types_roundtrip_encoded_bytes() {
    use mlkem_native::mlkem1024;

    let keypair_coins = [0x42; mlkem1024::KEYPAIR_COINS_BYTES];
    let (public_key, secret_key) = mlkem1024::keypair_derand(&keypair_coins).unwrap();
    let imported_public_key = mlkem1024::PublicKey::from_bytes(*public_key.as_bytes()).unwrap();
    let imported_secret_key = mlkem1024::SecretKey::from_bytes(*secret_key.as_bytes()).unwrap();

    assert_eq!(imported_public_key.as_bytes(), public_key.as_bytes());
    assert_eq!(imported_secret_key.as_bytes(), secret_key.as_bytes());
}

#[cfg(all(feature = "mlkem1024", feature = "decapsulate"))]
#[test]
fn invalid_secret_key_is_rejected() {
    use mlkem_native::{mlkem1024, Error};

    let secret_key = [0; mlkem1024::SECRET_KEY_BYTES];

    assert_eq!(
        mlkem1024::check_sk(&secret_key),
        Err(Error::InvalidSecretKey)
    );
    assert!(matches!(
        mlkem1024::SecretKey::from_bytes(secret_key),
        Err(Error::InvalidSecretKey)
    ));
}
