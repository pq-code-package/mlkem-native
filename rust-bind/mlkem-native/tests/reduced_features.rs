// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

#![cfg(all(
    feature = "mlkem1024",
    any(feature = "keygen", feature = "encapsulate", feature = "decapsulate")
))]

#[allow(dead_code)]
mod test_vectors {
    include!("data/test_vectors.rs");
}

// With one operation enabled, that operation alone still matches the C test
// vectors.

#[cfg(feature = "keygen")]
#[test]
fn keygen_alone() {
    use mlkem_native::mlkem1024;
    use test_vectors::mlkem1024 as expected;

    let (public_key, secret_key) = mlkem1024::keypair_derand(&test_vectors::KEYPAIR_COINS).unwrap();
    assert_eq!(public_key.as_bytes(), &expected::PK);
    assert_eq!(secret_key.as_bytes(), &expected::SK);
}

#[cfg(feature = "encapsulate")]
#[test]
fn encapsulate_alone() {
    use mlkem_native::mlkem1024;
    use test_vectors::mlkem1024 as expected;

    mlkem1024::check_pk(&expected::PK).unwrap();
    let public_key = mlkem1024::PublicKey::from_bytes(expected::PK).unwrap();
    let (ciphertext, shared_secret) =
        mlkem1024::enc_derand(&public_key, &test_vectors::ENCAPSULATION_COINS).unwrap();
    assert_eq!(ciphertext.as_bytes(), &expected::CT);
    assert_eq!(shared_secret.as_bytes(), &expected::SS);
}

#[cfg(feature = "decapsulate")]
#[test]
fn decapsulate_alone() {
    use mlkem_native::mlkem1024;
    use test_vectors::mlkem1024 as expected;

    mlkem1024::check_sk(&expected::SK).unwrap();
    let secret_key = mlkem1024::SecretKey::from_bytes(expected::SK).unwrap();
    let ciphertext = mlkem1024::Ciphertext::from_bytes(expected::CT);
    let shared_secret = mlkem1024::dec(&ciphertext, &secret_key).unwrap();
    assert_eq!(shared_secret.as_bytes(), &expected::SS);
}
