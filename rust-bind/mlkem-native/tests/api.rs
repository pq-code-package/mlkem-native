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

            // The randomized tests of `test/src/test_mlkem.c` of the
            // mlkem-native repository, in the same order and with the coins
            // drawn from notrandombytes as the randomized C API draws them,
            // so that they see the keys of the C tests.
            #[cfg(all(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
            mod randomized {
                use super::super::notrandombytes::NotRandomBytes;
                use super::{$level, Error};

                // `mlk_kem_keypair`.
                fn keypair(rng: &mut NotRandomBytes) -> ($level::PublicKey, $level::SecretKey) {
                    let mut coins = [0; $level::KEYPAIR_COINS_BYTES];
                    rng.fill(&mut coins);
                    $level::keypair_derand(&coins).unwrap()
                }

                // `mlk_kem_enc`, which draws its coins before it checks the
                // public key.
                fn encapsulate(
                    rng: &mut NotRandomBytes,
                    public_key: &$level::PublicKey,
                ) -> Result<($level::Ciphertext, $level::SharedSecret), Error> {
                    let mut coins = [0; $level::ENCAPSULATION_COINS_BYTES];
                    rng.fill(&mut coins);
                    $level::encapsulate_derand(public_key, &coins)
                }

                fn test_keys(rng: &mut NotRandomBytes) {
                    let (public_key, secret_key) = keypair(rng);
                    let (ciphertext, key_b) = encapsulate(rng, &public_key).unwrap();
                    let key_a = $level::decapsulate(&secret_key, &ciphertext).unwrap();
                    assert_eq!(key_a.as_bytes(), key_b.as_bytes());
                }

                // `test_keys` with every key, ciphertext and shared secret at
                // an odd address, through the `_into` functions.
                fn test_keys_unaligned(rng: &mut NotRandomBytes) {
                    #[repr(C, align(16))]
                    struct Unaligned<T> {
                        _pad: u8,
                        value: T,
                    }
                    fn unaligned<T>(value: T) -> Unaligned<T> {
                        Unaligned { _pad: 0, value }
                    }

                    let mut public_key = unaligned($level::PublicKey::zeroed());
                    let mut secret_key = unaligned($level::SecretKey::zeroed());
                    let mut ciphertext = unaligned($level::Ciphertext::zeroed());
                    let mut key_a = unaligned($level::SharedSecret::zeroed());
                    let mut key_b = unaligned($level::SharedSecret::zeroed());
                    for address in [
                        public_key.value.as_bytes().as_ptr(),
                        secret_key.value.as_bytes().as_ptr(),
                        ciphertext.value.as_bytes().as_ptr(),
                        key_a.value.as_bytes().as_ptr(),
                        key_b.value.as_bytes().as_ptr(),
                    ] {
                        assert_eq!(address as usize % 2, 1);
                    }

                    let mut coins = [0; $level::KEYPAIR_COINS_BYTES];
                    rng.fill(&mut coins);
                    $level::keypair_derand_into(
                        &coins,
                        &mut public_key.value,
                        &mut secret_key.value,
                    )
                    .unwrap();
                    let mut coins = [0; $level::ENCAPSULATION_COINS_BYTES];
                    rng.fill(&mut coins);
                    $level::encapsulate_derand_into(
                        &public_key.value,
                        &coins,
                        &mut ciphertext.value,
                        &mut key_b.value,
                    )
                    .unwrap();
                    $level::decapsulate_into(
                        &secret_key.value,
                        &ciphertext.value,
                        &mut key_a.value,
                    )
                    .unwrap();
                    assert_eq!(key_a.value.as_bytes(), key_b.value.as_bytes());
                }

                fn test_invalid_pk(rng: &mut NotRandomBytes) {
                    let (public_key, _) = keypair(rng);
                    encapsulate(rng, &public_key).unwrap();
                    // The first coefficient set to 4095 (0xfff).
                    let mut public_key = *public_key.as_bytes();
                    public_key[0] = 0xff;
                    public_key[1] |= 0x0f;
                    let public_key = $level::PublicKey::from_bytes(public_key);
                    assert!(matches!(
                        encapsulate(rng, &public_key),
                        Err(Error::InvalidPublicKey)
                    ));
                }

                fn test_invalid_sk_a(rng: &mut NotRandomBytes) {
                    let (public_key, secret_key) = keypair(rng);
                    let (ciphertext, key_b) = encapsulate(rng, &public_key).unwrap();
                    // The first 10 bytes replaced with random values.
                    let mut secret_key = *secret_key.as_bytes();
                    rng.fill(&mut secret_key[..10]);
                    let secret_key = $level::SecretKey::from_bytes(secret_key);
                    let key_a = $level::decapsulate(&secret_key, &ciphertext).unwrap();
                    assert_ne!(key_a.as_bytes(), key_b.as_bytes());
                }

                fn test_invalid_sk_b(rng: &mut NotRandomBytes) {
                    let (public_key, secret_key) = keypair(rng);
                    let (ciphertext, _) = encapsulate(rng, &public_key).unwrap();
                    // H(pk) replaced with random values: the hash check fails.
                    let mut secret_key = *secret_key.as_bytes();
                    let hash = $level::SECRET_KEY_BYTES - 64;
                    rng.fill(&mut secret_key[hash..hash + 32]);
                    let secret_key = $level::SecretKey::from_bytes(secret_key);
                    assert!(matches!(
                        $level::decapsulate(&secret_key, &ciphertext),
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
                    let key_a = $level::decapsulate(&secret_key, &ciphertext).unwrap();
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
                let (public_key, secret_key) =
                    $level::keypair_derand(&super::test_vectors::KEYPAIR_COINS).unwrap();
                assert_eq!(public_key.as_bytes(), &expected::PK);
                assert_eq!(secret_key.as_bytes(), &expected::SK);

                let mut public_key = $level::PublicKey::zeroed();
                let mut secret_key = $level::SecretKey::zeroed();
                $level::keypair_derand_into(
                    &super::test_vectors::KEYPAIR_COINS,
                    &mut public_key,
                    &mut secret_key,
                )
                .unwrap();
                assert_eq!(public_key.as_bytes(), &expected::PK);
                assert_eq!(secret_key.as_bytes(), &expected::SK);
            }

            #[cfg(feature = "encapsulate")]
            #[test]
            fn test_kem_expected_encaps() {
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

                let mut ciphertext = $level::Ciphertext::zeroed();
                let mut shared_secret = $level::SharedSecret::zeroed();
                $level::encapsulate_derand_into(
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
                let secret_key = $level::SecretKey::from_bytes(expected::SK);
                $level::validate_secret_key(&secret_key).unwrap();
                assert_eq!(secret_key.as_bytes(), &expected::SK);

                let ciphertext = $level::Ciphertext::from_bytes(expected::CT);
                let shared_secret = $level::decapsulate(&secret_key, &ciphertext).unwrap();
                assert_eq!(shared_secret.as_bytes(), &expected::SS);

                let mut shared_secret = $level::SharedSecret::zeroed();
                $level::decapsulate_into(&secret_key, &ciphertext, &mut shared_secret).unwrap();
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

                // Wrong lengths: one byte short, one byte long, and empty.
                let long_pk = [0; $level::PUBLIC_KEY_BYTES + 1];
                let long_sk = [0; $level::SECRET_KEY_BYTES + 1];
                let long_ct = [0; $level::CIPHERTEXT_BYTES + 1];
                for (pk, sk, ct) in [
                    (&expected::PK[1..], &expected::SK[1..], &expected::CT[1..]),
                    (&long_pk[..], &long_sk[..], &long_ct[..]),
                    (&[][..], &[][..], &[][..]),
                ] {
                    assert!(matches!(
                        $level::PublicKey::try_from(pk),
                        Err(Error::InvalidLength)
                    ));
                    assert!(matches!(
                        $level::SecretKey::try_from(sk),
                        Err(Error::InvalidLength)
                    ));
                    assert!(matches!(
                        $level::Ciphertext::try_from(ct),
                        Err(Error::InvalidLength)
                    ));
                }

                // An import into a key the caller owns; a wrong length leaves
                // the key unchanged.
                let mut secret_key = $level::SecretKey::zeroed();
                secret_key.copy_from_slice(&expected::SK).unwrap();
                assert_eq!(secret_key.as_bytes(), &expected::SK);
                assert_eq!(
                    secret_key.copy_from_slice(&long_sk),
                    Err(Error::InvalidLength)
                );
                assert_eq!(secret_key.as_bytes(), &expected::SK);
            }

            // `{:?}` shows no bytes of a secret key or a shared secret.
            #[test]
            fn debug_shows_no_secrets() {
                let secret_key = $level::SecretKey::from_bytes(expected::SK);
                assert_eq!(format!("{secret_key:?}"), "SecretKey([REDACTED])");
                let shared_secret = $level::SharedSecret::zeroed();
                assert_eq!(format!("{shared_secret:?}"), "SharedSecret([REDACTED])");
            }

            // Dropping a secret key or a shared secret zeroizes its bytes.
            #[cfg(feature = "decapsulate")]
            #[test]
            fn secrets_are_zeroized_when_dropped() {
                use core::mem::{size_of, MaybeUninit};

                // The bytes of a value of `T` once it is dropped. `T` is a
                // single byte array, so its bytes start at offset 0.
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

                let secret_key = $level::SecretKey::from_bytes(expected::SK);
                let shared_secret =
                    $level::decapsulate(&secret_key, &$level::Ciphertext::from_bytes(expected::CT))
                        .unwrap();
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

                // On error, `_into` zeroizes outputs that held other values.
                let (mut ciphertext, mut shared_secret) = $level::encapsulate_derand(
                    &$level::PublicKey::from_bytes(expected::PK),
                    &super::test_vectors::ENCAPSULATION_COINS,
                )
                .unwrap();
                assert_eq!(
                    $level::encapsulate_derand_into(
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

                // On error, `_into` zeroizes an output that held a secret.
                let mut shared_secret =
                    $level::decapsulate(&$level::SecretKey::from_bytes(expected::SK), &ciphertext)
                        .unwrap();
                assert_eq!(
                    $level::decapsulate_into(&secret_key, &ciphertext, &mut shared_secret),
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
