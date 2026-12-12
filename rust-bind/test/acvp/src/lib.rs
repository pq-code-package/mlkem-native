// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! The ACVP binaries of the Rust bindings, one per parameter set.
//!
//! They speak the command-line protocol of the ACVP driver
//! `test/acvp/acvp_mlkem.c` of the mlkem-native repository, so its test
//! client `acvp_client.py`, symlinked next to this crate, drives them: each
//! test case is one call, with arguments `NAME=HEX`, and the binary prints
//! its results as lines `NAME=HEX`.

pub use mlkem_native;

fn nibble(digit: u8) -> Option<u8> {
    match digit {
        b'0'..=b'9' => Some(digit - b'0'),
        b'a'..=b'f' => Some(digit - b'a' + 10),
        b'A'..=b'F' => Some(digit - b'A' + 10),
        _ => None,
    }
}

/// Decodes the argument `NAME=HEX`, with hex digits in either case. Returns
/// `None` if the argument has another name or the value is not hex.
pub fn decode_hex(name: &str, arg: &str) -> Option<Vec<u8>> {
    let hex = arg.strip_prefix(name)?.strip_prefix('=')?.as_bytes();
    if hex.len() % 2 != 0 {
        return None;
    }
    (0..hex.len() / 2)
        .map(|i| Some((nibble(hex[2 * i])? << 4) | nibble(hex[2 * i + 1])?))
        .collect()
}

/// Decodes the argument `NAME=HEX` into exactly `N` bytes.
pub fn decode_array<const N: usize>(name: &str, arg: &str) -> Option<[u8; N]> {
    decode_hex(name, arg)?.try_into().ok()
}

/// Prints the line `NAME=HEX`, with upper-case hex digits.
pub fn print_hex(name: &str, bytes: &[u8]) {
    let hex: String = bytes.iter().map(|byte| format!("{byte:02X}")).collect();
    println!("{name}={hex}");
}

/// Defines `main` of the ACVP binary for `$level`, a parameter-set module of
/// `mlkem_native`. The protocol is that of the ACVP driver
/// `test/acvp/acvp_mlkem.c` of the mlkem-native repository:
///
/// ```text
/// acvp_mlkem{lvl} --info
/// acvp_mlkem{lvl} keyGen AFT z=HEX d=HEX
/// acvp_mlkem{lvl} encapDecap AFT encapsulation ek=HEX m=HEX
/// acvp_mlkem{lvl} encapDecap VAL decapsulation dk=HEX|seed=HEX c=HEX
/// acvp_mlkem{lvl} encapDecap VAL encapsulationKeyCheck ek=HEX
/// acvp_mlkem{lvl} encapDecap VAL decapsulationKeyCheck dk=HEX
/// ```
#[macro_export]
macro_rules! acvp_main {
    ($level:ident) => {
        use std::process::ExitCode;

        #[allow(unused_imports)]
        use $crate::mlkem_native::$level::{
            self as kem, Ciphertext, PublicKey, SecretKey, SharedSecret,
        };
        #[allow(unused_imports)]
        use $crate::{decode_array, decode_hex, print_hex};

        const USAGE: &str = concat!(
            "acvp_",
            stringify!($level),
            " [encapDecap|keyGen] [AFT|VAL] {test specific arguments}"
        );
        #[allow(dead_code)]
        const KEYGEN_USAGE: &str = concat!("acvp_", stringify!($level), " keyGen AFT z=HEX d=HEX");
        #[allow(dead_code)]
        const ENCAPS_USAGE: &str = concat!(
            "acvp_",
            stringify!($level),
            " encapDecap AFT encapsulation ek=HEX m=HEX"
        );
        #[allow(dead_code)]
        const DECAPS_USAGE: &str = concat!(
            "acvp_",
            stringify!($level),
            " encapDecap VAL decapsulation dk=HEX|seed=HEX c=HEX"
        );

        fn main() -> ExitCode {
            let args: Vec<String> = std::env::args().skip(1).collect();
            let args: Vec<&str> = args.iter().map(String::as_str).collect();
            let result: Result<(), String> = match args.as_slice() {
                ["--info"] => {
                    info();
                    Ok(())
                }
                #[cfg(feature = "keygen")]
                ["keyGen", "AFT", z, d] => key_gen(z, d),
                #[cfg(feature = "encapsulate")]
                ["encapDecap", "AFT", "encapsulation", ek, m] => encapsulation(ek, m),
                #[cfg(feature = "decapsulate")]
                ["encapDecap", "VAL", "decapsulation", dk, c] => decapsulation(dk, c),
                #[cfg(feature = "encapsulate")]
                ["encapDecap", "VAL", "encapsulationKeyCheck", ek] => {
                    encapsulation_key_check(ek);
                    Ok(())
                }
                #[cfg(feature = "decapsulate")]
                ["encapDecap", "VAL", "decapsulationKeyCheck", dk] => {
                    decapsulation_key_check(dk);
                    Ok(())
                }
                _ => Err(USAGE.into()),
            };
            match result {
                Ok(()) => ExitCode::SUCCESS,
                Err(message) => {
                    eprintln!("{message}");
                    ExitCode::FAILURE
                }
            }
        }

        /// Prints the ACVP functions of this build, for the client to select
        /// the test cases.
        fn info() {
            #[cfg(feature = "keygen")]
            {
                println!("keyGen");
            }
            #[cfg(feature = "encapsulate")]
            {
                println!("encapsulation");
                println!("encapsulationKeyCheck");
            }
            #[cfg(feature = "decapsulate")]
            {
                println!("decapsulation");
                println!("decapsulationKeyCheck");
            }
        }

        /// ML-KEM.KeyGen_internal(d, z) of FIPS 203 takes the coins d || z.
        #[cfg(feature = "keygen")]
        fn key_gen(z: &str, d: &str) -> Result<(), String> {
            let z: [u8; 32] = decode_array("z", z).ok_or(KEYGEN_USAGE)?;
            let d: [u8; 32] = decode_array("d", d).ok_or(KEYGEN_USAGE)?;
            let mut coins = [0; kem::KEYPAIR_COINS_BYTES];
            coins[..32].copy_from_slice(&d);
            coins[32..].copy_from_slice(&z);
            let mut public_key = PublicKey::uninit();
            let mut secret_key = SecretKey::uninit();
            kem::keypair_derand(&coins, &mut public_key, &mut secret_key)
                .map_err(|error| error.to_string())?;
            let mut ek = [0; kem::PUBLIC_KEY_BYTES];
            public_key.export(&mut ek);
            print_hex("ek", &ek);
            let mut dk = [0; kem::SECRET_KEY_BYTES];
            secret_key.export(&mut dk);
            print_hex("dk", &dk);
            Ok(())
        }

        #[cfg(feature = "encapsulate")]
        fn encapsulation(ek: &str, m: &str) -> Result<(), String> {
            let mut public_key = PublicKey::uninit();
            decode_hex("ek", ek)
                .and_then(|bytes| public_key.import(&bytes).ok())
                .ok_or(ENCAPS_USAGE)?;
            let coins = decode_array("m", m).ok_or(ENCAPS_USAGE)?;
            let mut ciphertext = Ciphertext::uninit();
            let mut shared_secret = SharedSecret::uninit();
            kem::encapsulate_derand(&public_key, &coins, &mut ciphertext, &mut shared_secret)
                .map_err(|error| error.to_string())?;
            print_hex("c", ciphertext.as_bytes());
            print_hex("k", shared_secret.as_bytes());
            Ok(())
        }

        #[cfg(feature = "decapsulate")]
        fn decapsulation(dk: &str, c: &str) -> Result<(), String> {
            // Key format "seed" gives the coins of key generation, d || z;
            // key format "expanded" gives the secret key.
            let mut secret_key = SecretKey::uninit();
            if dk.starts_with("seed=") {
                expand_seed(dk, &mut secret_key)?;
            } else {
                decode_hex("dk", dk)
                    .and_then(|bytes| secret_key.import(&bytes).ok())
                    .ok_or(DECAPS_USAGE)?;
            }
            let ciphertext = decode_hex("c", c)
                .and_then(|bytes| Ciphertext::try_from(bytes.as_slice()).ok())
                .ok_or(DECAPS_USAGE)?;
            let mut shared_secret = SharedSecret::uninit();
            kem::decapsulate(&secret_key, &ciphertext, &mut shared_secret)
                .map_err(|error| error.to_string())?;
            print_hex("k", shared_secret.as_bytes());
            Ok(())
        }

        #[cfg(all(feature = "decapsulate", feature = "keygen"))]
        fn expand_seed(seed: &str, secret_key: &mut SecretKey) -> Result<(), String> {
            let coins = decode_array("seed", seed).ok_or(DECAPS_USAGE)?;
            kem::keypair_derand(&coins, &mut PublicKey::uninit(), secret_key)
                .map_err(|error| error.to_string())
        }

        #[cfg(all(feature = "decapsulate", not(feature = "keygen")))]
        fn expand_seed(_: &str, _: &mut SecretKey) -> Result<(), String> {
            Err("seed key format requires the keyGen API".into())
        }

        // A key of the wrong length fails the import, which counts as failing
        // the check, as in `acvp_mlkem.c`.
        #[cfg(feature = "encapsulate")]
        fn encapsulation_key_check(ek: &str) {
            let mut public_key = PublicKey::uninit();
            let passed = decode_hex("ek", ek)
                .is_some_and(|bytes| public_key.import(&bytes).is_ok())
                && kem::validate_public_key(&public_key).is_ok();
            println!("testPassed={}", u8::from(passed));
        }

        #[cfg(feature = "decapsulate")]
        fn decapsulation_key_check(dk: &str) {
            let mut secret_key = SecretKey::uninit();
            let passed = decode_hex("dk", dk)
                .is_some_and(|bytes| secret_key.import(&bytes).is_ok())
                && kem::validate_secret_key(&secret_key).is_ok();
            println!("testPassed={}", u8::from(passed));
        }
    };
}
