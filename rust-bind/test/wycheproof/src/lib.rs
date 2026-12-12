// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! The Wycheproof binaries of the Rust bindings, one per parameter set.
//!
//! They speak the command-line protocol of the Wycheproof driver
//! `test/wycheproof/wycheproof_mlkem.c` of the mlkem-native repository, so
//! its test client `wycheproof_client.py`, symlinked next to this crate,
//! drives them: each test case is one call, with arguments `NAME=HEX`, and
//! the binary prints its results as lines `NAME=HEX`.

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

/// Defines `main` of the Wycheproof binary for `$level`, a parameter-set
/// module of `mlkem_native`. The protocol is that of the Wycheproof driver
/// `test/wycheproof/wycheproof_mlkem.c` of the mlkem-native repository:
///
/// ```text
/// wycheproof_mlkem{lvl} --info
/// wycheproof_mlkem{lvl} keygen_seed seed=HEX
/// wycheproof_mlkem{lvl} encaps ek=HEX m=HEX
/// wycheproof_mlkem{lvl} decaps dk=HEX c=HEX
/// ```
///
/// An argument that does not decode, or a key of the wrong length, gives
/// `decode_error=1`, and a key that fails the FIPS 203 check gives `valid=0`.
#[macro_export]
macro_rules! wycheproof_main {
    ($level:ident) => {
        use std::process::ExitCode;

        #[allow(unused_imports)]
        use $crate::mlkem_native::$level::{
            self as kem, Ciphertext, PublicKey, SecretKey, SharedSecret,
        };
        #[allow(unused_imports)]
        use $crate::mlkem_native::Error;
        #[allow(unused_imports)]
        use $crate::{decode_array, decode_hex, print_hex};

        const USAGE: &str = concat!(
            "Usage:\n",
            "  wycheproof_",
            stringify!($level),
            " --info\n",
            "  wycheproof_",
            stringify!($level),
            " keygen_seed seed=HEX\n",
            "  wycheproof_",
            stringify!($level),
            " encaps ek=HEX m=HEX\n",
            "  wycheproof_",
            stringify!($level),
            " decaps dk=HEX c=HEX"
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
                ["keygen_seed", seed] => keygen_seed(seed),
                #[cfg(feature = "encapsulate")]
                ["encaps", ek, m] => encaps(ek, m),
                #[cfg(feature = "decapsulate")]
                ["decaps", dk, c] => decaps(dk, c),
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

        /// Prints the modes of this build, for the client to select the test
        /// files.
        fn info() {
            #[cfg(feature = "keygen")]
            {
                println!("keygen_seed");
            }
            #[cfg(feature = "encapsulate")]
            {
                println!("encaps");
            }
            #[cfg(feature = "decapsulate")]
            {
                println!("decaps");
            }
        }

        #[cfg(feature = "keygen")]
        fn keygen_seed(seed: &str) -> Result<(), String> {
            let Some(coins) = decode_array("seed", seed) else {
                println!("decode_error=1");
                return Ok(());
            };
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
        fn encaps(ek: &str, m: &str) -> Result<(), String> {
            let mut public_key = PublicKey::uninit();
            let imported =
                decode_hex("ek", ek).is_some_and(|bytes| public_key.import(&bytes).is_ok());
            let (true, Some(coins)) = (imported, decode_array("m", m)) else {
                println!("decode_error=1");
                return Ok(());
            };
            let mut ciphertext = Ciphertext::uninit();
            let mut shared_secret = SharedSecret::uninit();
            match kem::encapsulate_derand(&public_key, &coins, &mut ciphertext, &mut shared_secret)
            {
                Ok(()) => {
                    print_hex("c", ciphertext.as_bytes());
                    print_hex("K", shared_secret.as_bytes());
                }
                // A rejected key is a test result; any other error fails.
                Err(Error::InvalidPublicKey) => println!("valid=0"),
                Err(error) => return Err(error.to_string()),
            }
            Ok(())
        }

        #[cfg(feature = "decapsulate")]
        fn decaps(dk: &str, c: &str) -> Result<(), String> {
            let mut secret_key = SecretKey::uninit();
            let imported =
                decode_hex("dk", dk).is_some_and(|bytes| secret_key.import(&bytes).is_ok());
            let ciphertext =
                decode_hex("c", c).and_then(|bytes| Ciphertext::try_from(bytes.as_slice()).ok());
            let (true, Some(ciphertext)) = (imported, ciphertext) else {
                println!("decode_error=1");
                return Ok(());
            };
            let mut shared_secret = SharedSecret::uninit();
            match kem::decapsulate(&secret_key, &ciphertext, &mut shared_secret) {
                Ok(()) => print_hex("K", shared_secret.as_bytes()),
                // A rejected key is a test result; any other error fails.
                Err(Error::InvalidSecretKey) => println!("valid=0"),
                Err(error) => return Err(error.to_string()),
            }
            Ok(())
        }
    };
}
