// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The same tests for every parameter set, each enabled with the operations
// it needs. CI also runs them with one operation at a time, through
// `rust-bind/scripts/tests func --features ...`.

#[allow(dead_code)]
mod test_vectors {
    include!("data/test_vectors.rs");
}

#[allow(dead_code)]
#[path = "support/notrandombytes.rs"]
mod notrandombytes;

/// The rounds of the randomized tests, as `NTESTS_FUNC` in
/// `test/src/test_mlkem.c` of the mlkem-native repository.
#[allow(dead_code)]
const NTESTS_FUNC: usize = 1000;

// The port of notrandombytes gives the stream from which the test vectors
// were generated.
#[test]
fn notrandombytes_matches_the_c_tests() {
    let mut coins = [0; 64];
    notrandombytes::NotRandomBytes::new().fill(&mut coins);
    assert_eq!(coins, test_vectors::KEYPAIR_COINS);
    let mut coins = [0; 32];
    notrandombytes::NotRandomBytes::new().fill(&mut coins);
    assert_eq!(coins, test_vectors::ENCAPSULATION_COINS);
}

macro_rules! test_level {
    ($feature:literal, $level:ident) => {
        #[cfg(feature = $feature)]
        mod $level {
            #[allow(unused_imports)]
            use super::test_vectors::$level as expected;
            #[allow(unused_imports)]
            use mlkem_native::{$level, Error};

            // Keys from and to their FIPS 203 encodings.
            #[allow(dead_code)]
            fn import_pk(bytes: &[u8]) -> $level::PublicKey {
                let mut public_key = $level::PublicKey::uninit();
                public_key.import(bytes).unwrap();
                public_key
            }

            #[allow(dead_code)]
            fn import_sk(bytes: &[u8]) -> $level::SecretKey {
                let mut secret_key = $level::SecretKey::uninit();
                secret_key.import(bytes).unwrap();
                secret_key
            }

            #[allow(dead_code)]
            fn export_pk(public_key: &$level::PublicKey) -> [u8; $level::PUBLIC_KEY_BYTES] {
                let mut bytes = [0; $level::PUBLIC_KEY_BYTES];
                public_key.export(&mut bytes);
                bytes
            }

            #[allow(dead_code)]
            fn export_sk(secret_key: &$level::SecretKey) -> [u8; $level::SECRET_KEY_BYTES] {
                let mut bytes = [0; $level::SECRET_KEY_BYTES];
                secret_key.export(&mut bytes);
                bytes
            }

            // The randomized tests of `test/src/test_mlkem.c` of the
            // mlkem-native repository, in the same order and with the coins
            // drawn from notrandombytes as the randomized C API draws them,
            // so that they see the keys of the C tests.
            #[cfg(all(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
            mod randomized {
                use super::super::notrandombytes::NotRandomBytes;
                use super::{export_pk, export_sk, import_pk, import_sk, $level, Error};

                // `mlk_kem_keypair`.
                fn keypair(rng: &mut NotRandomBytes) -> ($level::PublicKey, $level::SecretKey) {
                    let mut coins = [0; $level::KEYPAIR_COINS_BYTES];
                    rng.fill(&mut coins);
                    let mut public_key = $level::PublicKey::uninit();
                    let mut secret_key = $level::SecretKey::uninit();
                    $level::keypair_derand(&coins, &mut public_key, &mut secret_key).unwrap();
                    (public_key, secret_key)
                }

                // `mlk_kem_enc`, which draws its coins before it checks the
                // public key.
                fn encapsulate(
                    rng: &mut NotRandomBytes,
                    public_key: &$level::PublicKey,
                ) -> Result<($level::Ciphertext, $level::SharedSecret), Error> {
                    let mut coins = [0; $level::ENCAPSULATION_COINS_BYTES];
                    rng.fill(&mut coins);
                    let mut ciphertext = $level::Ciphertext::uninit();
                    let mut shared_secret = $level::SharedSecret::uninit();
                    $level::encapsulate_derand(
                        public_key,
                        &coins,
                        &mut ciphertext,
                        &mut shared_secret,
                    )?;
                    Ok((ciphertext, shared_secret))
                }

                fn decapsulate(
                    secret_key: &$level::SecretKey,
                    ciphertext: &$level::Ciphertext,
                ) -> Result<$level::SharedSecret, Error> {
                    let mut shared_secret = $level::SharedSecret::uninit();
                    $level::decapsulate(secret_key, ciphertext, &mut shared_secret)?;
                    Ok(shared_secret)
                }

                fn test_keys(rng: &mut NotRandomBytes) {
                    let (public_key, secret_key) = keypair(rng);
                    let (ciphertext, key_b) = encapsulate(rng, &public_key).unwrap();
                    let key_a = decapsulate(&secret_key, &ciphertext).unwrap();
                    assert_eq!(key_a.as_bytes(), key_b.as_bytes());
                }

                // `test_keys` with every key, ciphertext and shared secret at
                // an odd address.
                fn test_keys_unaligned(rng: &mut NotRandomBytes) {
                    #[repr(C, align(16))]
                    struct Unaligned<T> {
                        _pad: u8,
                        value: T,
                    }
                    fn unaligned<T>(value: T) -> Unaligned<T> {
                        Unaligned { _pad: 0, value }
                    }

                    let mut public_key = unaligned($level::PublicKey::uninit());
                    let mut secret_key = unaligned($level::SecretKey::uninit());
                    let mut ciphertext = unaligned($level::Ciphertext::uninit());
                    let mut key_a = unaligned($level::SharedSecret::uninit());
                    let mut key_b = unaligned($level::SharedSecret::uninit());
                    for address in [
                        core::ptr::from_ref(&public_key.value).cast::<u8>(),
                        core::ptr::from_ref(&secret_key.value).cast::<u8>(),
                        ciphertext.value.as_bytes().as_ptr(),
                        key_a.value.as_bytes().as_ptr(),
                        key_b.value.as_bytes().as_ptr(),
                    ] {
                        assert_eq!(address as usize % 2, 1);
                    }

                    let mut coins = [0; $level::KEYPAIR_COINS_BYTES];
                    rng.fill(&mut coins);
                    $level::keypair_derand(&coins, &mut public_key.value, &mut secret_key.value)
                        .unwrap();
                    let mut coins = [0; $level::ENCAPSULATION_COINS_BYTES];
                    rng.fill(&mut coins);
                    $level::encapsulate_derand(
                        &public_key.value,
                        &coins,
                        &mut ciphertext.value,
                        &mut key_b.value,
                    )
                    .unwrap();
                    $level::decapsulate(&secret_key.value, &ciphertext.value, &mut key_a.value)
                        .unwrap();
                    assert_eq!(key_a.value.as_bytes(), key_b.value.as_bytes());
                }

                fn test_invalid_pk(rng: &mut NotRandomBytes) {
                    let (public_key, _) = keypair(rng);
                    encapsulate(rng, &public_key).unwrap();
                    // The first coefficient set to 4095 (0xfff).
                    let mut public_key = export_pk(&public_key);
                    public_key[0] = 0xff;
                    public_key[1] |= 0x0f;
                    let public_key = import_pk(&public_key);
                    assert!(matches!(
                        encapsulate(rng, &public_key),
                        Err(Error::InvalidPublicKey)
                    ));
                }

                fn test_invalid_sk_a(rng: &mut NotRandomBytes) {
                    let (public_key, secret_key) = keypair(rng);
                    let (ciphertext, key_b) = encapsulate(rng, &public_key).unwrap();
                    // The first 10 bytes replaced with random values.
                    let mut secret_key = export_sk(&secret_key);
                    rng.fill(&mut secret_key[..10]);
                    let secret_key = import_sk(&secret_key);
                    let key_a = decapsulate(&secret_key, &ciphertext).unwrap();
                    assert_ne!(key_a.as_bytes(), key_b.as_bytes());
                }

                fn test_invalid_sk_b(rng: &mut NotRandomBytes) {
                    let (public_key, secret_key) = keypair(rng);
                    let (ciphertext, _) = encapsulate(rng, &public_key).unwrap();
                    // H(pk) replaced with random values: the hash check fails.
                    let mut secret_key = export_sk(&secret_key);
                    let hash = $level::SECRET_KEY_BYTES - 64;
                    rng.fill(&mut secret_key[hash..hash + 32]);
                    let secret_key = import_sk(&secret_key);
                    assert!(matches!(
                        decapsulate(&secret_key, &ciphertext),
                        Err(Error::InvalidSecretKey)
                    ));
                }

                fn test_invalid_ciphertext(rng: &mut NotRandomBytes) {
                    // A nonzero byte, and a position as a native `size_t`.
                    let mut b = [0];
                    while b[0] == 0 {
                        rng.fill(&mut b);
                    }
                    let mut pos = [0; core::mem::size_of::<usize>()];
                    rng.fill(&mut pos);
                    let pos = usize::from_ne_bytes(pos);

                    let (public_key, secret_key) = keypair(rng);
                    let (ciphertext, key_b) = encapsulate(rng, &public_key).unwrap();
                    let mut ciphertext = *ciphertext.as_bytes();
                    ciphertext[pos % $level::CIPHERTEXT_BYTES] ^= b[0];
                    let ciphertext = $level::Ciphertext::from_bytes(ciphertext);
                    let key_a = decapsulate(&secret_key, &ciphertext).unwrap();
                    assert_ne!(key_a.as_bytes(), key_b.as_bytes());
                }

                #[test]
                fn randomized() {
                    let mut rng = NotRandomBytes::new();
                    for _ in 0..super::super::NTESTS_FUNC {
                        test_keys(&mut rng);
                        test_keys_unaligned(&mut rng);
                        test_invalid_pk(&mut rng);
                        test_invalid_sk_a(&mut rng);
                        test_invalid_sk_b(&mut rng);
                        test_invalid_ciphertext(&mut rng);
                    }
                }
            }

            // Each operation on its own gives the test vectors of the
            // mlkem-native C tests, so these tests hold for any set of
            // enabled operations. They are named after their counterparts
            // in `test/src/test_mlkem.c` of the mlkem-native repository.

            #[cfg(feature = "keygen")]
            #[test]
            fn test_kem_expected_keygen() {
                let mut public_key = $level::PublicKey::uninit();
                let mut secret_key = $level::SecretKey::uninit();
                $level::keypair_derand(
                    &super::test_vectors::KEYPAIR_COINS,
                    &mut public_key,
                    &mut secret_key,
                )
                .unwrap();
                assert_eq!(export_pk(&public_key), expected::PK);
                assert_eq!(export_sk(&secret_key), expected::SK);
            }

            #[cfg(feature = "encapsulate")]
            #[test]
            fn test_kem_expected_encaps() {
                let public_key = import_pk(&expected::PK);
                $level::validate_public_key(&public_key).unwrap();
                assert_eq!(export_pk(&public_key), expected::PK);

                let mut ciphertext = $level::Ciphertext::uninit();
                let mut shared_secret = $level::SharedSecret::uninit();
                $level::encapsulate_derand(
                    &public_key,
                    &super::test_vectors::ENCAPSULATION_COINS,
                    &mut ciphertext,
                    &mut shared_secret,
                )
                .unwrap();
                assert_eq!(ciphertext.as_bytes(), &expected::CT);
                assert_eq!(shared_secret.as_bytes(), &expected::SS);
            }

            #[cfg(feature = "decapsulate")]
            #[test]
            fn test_kem_expected_decaps() {
                let secret_key = import_sk(&expected::SK);
                $level::validate_secret_key(&secret_key).unwrap();
                assert_eq!(export_sk(&secret_key), expected::SK);

                let ciphertext = $level::Ciphertext::from_bytes(expected::CT);
                let mut shared_secret = $level::SharedSecret::uninit();
                $level::decapsulate(&secret_key, &ciphertext, &mut shared_secret).unwrap();
                assert_eq!(shared_secret.as_bytes(), &expected::SS);
            }

            #[test]
            fn imports_check_the_length() {
                assert_eq!(export_pk(&import_pk(&expected::PK)), expected::PK);
                assert_eq!(export_sk(&import_sk(&expected::SK)), expected::SK);
                assert_eq!(
                    $level::Ciphertext::try_from(&expected::CT[..])
                        .unwrap()
                        .as_bytes(),
                    &expected::CT
                );

                // Wrong lengths: one byte short, one byte long, and empty. A
                // failed import leaves the key unchanged.
                let long_pk = [0; $level::PUBLIC_KEY_BYTES + 1];
                let long_sk = [0; $level::SECRET_KEY_BYTES + 1];
                let long_ct = [0; $level::CIPHERTEXT_BYTES + 1];
                for (pk, sk, ct) in [
                    (&expected::PK[1..], &expected::SK[1..], &expected::CT[1..]),
                    (&long_pk[..], &long_sk[..], &long_ct[..]),
                    (&[][..], &[][..], &[][..]),
                ] {
                    let mut public_key = import_pk(&expected::PK);
                    assert_eq!(public_key.import(pk), Err(Error::InvalidLength));
                    assert_eq!(export_pk(&public_key), expected::PK);
                    let mut secret_key = import_sk(&expected::SK);
                    assert_eq!(secret_key.import(sk), Err(Error::InvalidLength));
                    assert_eq!(export_sk(&secret_key), expected::SK);
                    assert!(matches!(
                        $level::Ciphertext::try_from(ct),
                        Err(Error::InvalidLength)
                    ));
                }
            }

            // `{:?}` shows no bytes of a secret key or a shared secret.
            #[test]
            fn debug_shows_no_secrets() {
                let secret_key = import_sk(&expected::SK);
                assert_eq!(format!("{secret_key:?}"), "SecretKey([REDACTED])");
                let shared_secret = $level::SharedSecret::uninit();
                assert_eq!(format!("{shared_secret:?}"), "SharedSecret([REDACTED])");
            }

            // Dropping a secret key or a shared secret zeroizes its bytes.
            #[cfg(feature = "decapsulate")]
            #[test]
            fn secrets_are_zeroized_when_dropped() {
                use core::mem::{size_of, MaybeUninit};

                // The bytes of a value of `T` once it is dropped. `T` is
                // stored as a single byte array at present, so its bytes
                // start at offset 0.
                fn bytes_after_drop<T, const N: usize>(value: T) -> [u8; N] {
                    assert_eq!(size_of::<T>(), N);
                    let mut slot = MaybeUninit::new(value);
                    // SAFETY: `slot` holds a `T`, which is dropped once here;
                    // its storage stays valid, and its N bytes, written by
                    // the zeroization, are initialized.
                    unsafe {
                        core::ptr::drop_in_place(slot.as_mut_ptr());
                        core::ptr::read(slot.as_ptr().cast::<[u8; N]>())
                    }
                }

                let secret_key = import_sk(&expected::SK);
                let ciphertext = $level::Ciphertext::from_bytes(expected::CT);
                let mut shared_secret = $level::SharedSecret::uninit();
                $level::decapsulate(&secret_key, &ciphertext, &mut shared_secret).unwrap();
                assert_eq!(shared_secret.as_bytes(), &expected::SS);
                assert_eq!(
                    bytes_after_drop::<_, { $level::SECRET_KEY_BYTES }>(secret_key),
                    [0; $level::SECRET_KEY_BYTES]
                );
                assert_eq!(
                    bytes_after_drop::<_, { $level::SHARED_SECRET_BYTES }>(shared_secret),
                    [0; $level::SHARED_SECRET_BYTES]
                );
            }

            // A modified ciphertext decapsulates to the implicit-rejection key
            // SHAKE256(z || c', 32) of FIPS 203, which `scripts/autogen` of the
            // mlkem-native repository computes with Python's hashlib.
            #[cfg(feature = "decapsulate")]
            #[test]
            fn implicit_rejection() {
                let secret_key = import_sk(&expected::SK);
                let mut ciphertext = expected::CT;
                ciphertext[0] ^= 1;

                let ciphertext = $level::Ciphertext::from_bytes(ciphertext);
                let mut shared_secret = $level::SharedSecret::uninit();
                $level::decapsulate(&secret_key, &ciphertext, &mut shared_secret).unwrap();
                assert_eq!(shared_secret.as_bytes(), &expected::REJECTION_SS);
                assert_ne!(shared_secret.as_bytes(), &expected::SS);
            }

            #[cfg(feature = "encapsulate")]
            #[test]
            fn placeholder_public_key_is_rejected() {
                let public_key = $level::PublicKey::uninit();
                assert_eq!(
                    $level::validate_public_key(&public_key),
                    Err(Error::InvalidPublicKey)
                );
                assert_eq!(
                    $level::encapsulate_derand(
                        &public_key,
                        &super::test_vectors::ENCAPSULATION_COINS,
                        &mut $level::Ciphertext::uninit(),
                        &mut $level::SharedSecret::uninit(),
                    ),
                    Err(Error::InvalidPublicKey)
                );
            }

            #[cfg(feature = "decapsulate")]
            #[test]
            fn placeholder_secret_key_is_rejected() {
                let secret_key = $level::SecretKey::uninit();
                assert_eq!(
                    $level::validate_secret_key(&secret_key),
                    Err(Error::InvalidSecretKey)
                );
                assert_eq!(
                    $level::decapsulate(
                        &secret_key,
                        &$level::Ciphertext::from_bytes(expected::CT),
                        &mut $level::SharedSecret::uninit(),
                    ),
                    Err(Error::InvalidSecretKey)
                );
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
                let public_key = import_pk(&public_key);
                assert_eq!(
                    $level::validate_public_key(&public_key),
                    Err(Error::InvalidPublicKey)
                );

                // Encapsulation fails, and zeroizes outputs that held other
                // values.
                let mut ciphertext = $level::Ciphertext::uninit();
                let mut shared_secret = $level::SharedSecret::uninit();
                $level::encapsulate_derand(
                    &import_pk(&expected::PK),
                    &super::test_vectors::ENCAPSULATION_COINS,
                    &mut ciphertext,
                    &mut shared_secret,
                )
                .unwrap();
                assert_eq!(
                    $level::encapsulate_derand(
                        &public_key,
                        &super::test_vectors::ENCAPSULATION_COINS,
                        &mut ciphertext,
                        &mut shared_secret,
                    ),
                    Err(Error::InvalidPublicKey)
                );
                assert_eq!(ciphertext.as_bytes(), &[0; $level::CIPHERTEXT_BYTES]);
                assert_eq!(shared_secret.as_bytes(), &[0; $level::SHARED_SECRET_BYTES]);
            }

            // The valid secret key with one byte of its embedded H(pk) flipped:
            // the hash check of FIPS 203 fails.
            #[cfg(feature = "decapsulate")]
            #[test]
            fn secret_key_with_wrong_public_key_hash_is_rejected() {
                let mut secret_key = expected::SK;
                secret_key[$level::SECRET_KEY_BYTES - 64] ^= 1;

                // Import does not check the key; validation and decapsulation do.
                let invalid_secret_key = import_sk(&secret_key);
                assert_eq!(
                    $level::validate_secret_key(&invalid_secret_key),
                    Err(Error::InvalidSecretKey)
                );

                // Decapsulation fails, and zeroizes an output that held a
                // secret.
                let valid_secret_key = import_sk(&expected::SK);
                let ciphertext = $level::Ciphertext::from_bytes(expected::CT);
                let mut shared_secret = $level::SharedSecret::uninit();
                $level::decapsulate(&valid_secret_key, &ciphertext, &mut shared_secret).unwrap();
                assert_eq!(
                    $level::decapsulate(&invalid_secret_key, &ciphertext, &mut shared_secret),
                    Err(Error::InvalidSecretKey)
                );
                assert_eq!(shared_secret.as_bytes(), &[0; $level::SHARED_SECRET_BYTES]);
            }
        }
    };
}

test_level!("mlkem512", mlkem512);
test_level!("mlkem768", mlkem768);
test_level!("mlkem1024", mlkem1024);
