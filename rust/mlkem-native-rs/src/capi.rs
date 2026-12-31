// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! C API: the functions of `mlkem/mlkem_native.h`, under the names of a C
//! build for multiple parameter sets with `MLK_CONFIG_NAMESPACE_PREFIX`. As
//! in C, that prefix is a build-time setting: the environment variable of
//! the same name, with the default in `rust/.cargo/config.toml`.
//!
//! The functions have the requirements that `mlkem_native.h` documents: each
//! pointer is valid for the size of its parameter, and outputs do not overlap
//! any other argument.

use core::ffi::c_int;

use crate::common::Error;
use crate::fips202::fips202::shake256;

/// The return value of the C API.
fn to_c(result: Result<(), Error>) -> c_int {
    match result {
        Ok(()) => 0,
        Err(err) => err as c_int,
    }
}

/// The bytes at `ptr`. C callers may pass a null pointer for no bytes, which
/// Rust does not allow in a slice.
///
/// # Safety
///
/// Unless `len` is 0, `ptr` is valid for reads of `len` bytes.
unsafe fn bytes<'a>(ptr: *const u8, len: usize) -> &'a [u8] {
    if len == 0 {
        return &[];
    }
    // SAFETY: See above.
    unsafe { core::slice::from_raw_parts(ptr, len) }
}

/// Like [`bytes`], for writing.
///
/// # Safety
///
/// Unless `len` is 0, `ptr` is valid for reads and writes of `len` bytes, and
/// nothing else uses them.
unsafe fn bytes_mut<'a>(ptr: *mut u8, len: usize) -> &'a mut [u8] {
    if len == 0 {
        return &mut [];
    }
    // SAFETY: See above.
    unsafe { core::slice::from_raw_parts_mut(ptr, len) }
}

macro_rules! define_capi {
    ($level:ident, $feature:literal, $set:literal) => {
        #[cfg(feature = $feature)]
        #[allow(clippy::missing_safety_doc)]
        pub mod $level {
            use super::*;
            use crate::params::{MLKEM_SSBYTES, MLKEM_SYMBYTES};
            use crate::$level::*;

            #[cfg(feature = "keygen")]
            #[export_name = concat!(env!("MLK_CONFIG_NAMESPACE_PREFIX"), $set, "_keypair_derand")]
            pub unsafe extern "C" fn keypair_derand(
                pk: *mut [u8; MLKEM_INDCCA_PUBLICKEYBYTES],
                sk: *mut [u8; MLKEM_INDCCA_SECRETKEYBYTES],
                coins: *const [u8; 2 * MLKEM_SYMBYTES],
            ) -> c_int {
                // SAFETY: See the module documentation.
                to_c(unsafe { kem_keypair_derand(&mut *pk, &mut *sk, &*coins) })
            }

            #[cfg(all(feature = "keygen", feature = "randomized"))]
            #[export_name = concat!(env!("MLK_CONFIG_NAMESPACE_PREFIX"), $set, "_keypair")]
            pub unsafe extern "C" fn keypair(
                pk: *mut [u8; MLKEM_INDCCA_PUBLICKEYBYTES],
                sk: *mut [u8; MLKEM_INDCCA_SECRETKEYBYTES],
            ) -> c_int {
                // SAFETY: See the module documentation.
                to_c(unsafe { kem_keypair(&mut *pk, &mut *sk) })
            }

            #[cfg(feature = "encapsulate")]
            #[export_name = concat!(env!("MLK_CONFIG_NAMESPACE_PREFIX"), $set, "_enc_derand")]
            pub unsafe extern "C" fn enc_derand(
                ct: *mut [u8; MLKEM_INDCCA_CIPHERTEXTBYTES],
                ss: *mut [u8; MLKEM_SSBYTES],
                pk: *const [u8; MLKEM_INDCCA_PUBLICKEYBYTES],
                coins: *const [u8; MLKEM_SYMBYTES],
            ) -> c_int {
                // SAFETY: See the module documentation.
                to_c(unsafe { kem_enc_derand(&mut *ct, &mut *ss, &*pk, &*coins) })
            }

            #[cfg(all(feature = "encapsulate", feature = "randomized"))]
            #[export_name = concat!(env!("MLK_CONFIG_NAMESPACE_PREFIX"), $set, "_enc")]
            pub unsafe extern "C" fn enc(
                ct: *mut [u8; MLKEM_INDCCA_CIPHERTEXTBYTES],
                ss: *mut [u8; MLKEM_SSBYTES],
                pk: *const [u8; MLKEM_INDCCA_PUBLICKEYBYTES],
            ) -> c_int {
                // SAFETY: See the module documentation.
                to_c(unsafe { kem_enc(&mut *ct, &mut *ss, &*pk) })
            }

            #[cfg(feature = "decapsulate")]
            #[export_name = concat!(env!("MLK_CONFIG_NAMESPACE_PREFIX"), $set, "_dec")]
            pub unsafe extern "C" fn dec(
                ss: *mut [u8; MLKEM_SSBYTES],
                ct: *const [u8; MLKEM_INDCCA_CIPHERTEXTBYTES],
                sk: *const [u8; MLKEM_INDCCA_SECRETKEYBYTES],
            ) -> c_int {
                // SAFETY: See the module documentation.
                to_c(unsafe { kem_dec(&mut *ss, &*ct, &*sk) })
            }

            #[cfg(feature = "encapsulate")]
            #[export_name = concat!(env!("MLK_CONFIG_NAMESPACE_PREFIX"), $set, "_check_pk")]
            pub unsafe extern "C" fn check_pk(
                pk: *const [u8; MLKEM_INDCCA_PUBLICKEYBYTES],
            ) -> c_int {
                // SAFETY: See the module documentation.
                to_c(unsafe { kem_check_pk(&*pk) })
            }

            #[cfg(feature = "decapsulate")]
            #[export_name = concat!(env!("MLK_CONFIG_NAMESPACE_PREFIX"), $set, "_check_sk")]
            pub unsafe extern "C" fn check_sk(
                sk: *const [u8; MLKEM_INDCCA_SECRETKEYBYTES],
            ) -> c_int {
                // SAFETY: See the module documentation.
                to_c(unsafe { kem_check_sk(&*sk) })
            }

            /// Not in `mlkem_native.h`: `test/src/gen_KAT.c` uses this internal
            /// function of the C code to generate its coins.
            #[export_name = concat!(env!("MLK_CONFIG_NAMESPACE_PREFIX"), $set, "_shake256")]
            pub unsafe extern "C" fn mlk_shake256(
                output: *mut u8,
                outlen: usize,
                input: *const u8,
                inlen: usize,
            ) -> c_int {
                // SAFETY: See the module documentation.
                let (output, input) = unsafe { (bytes_mut(output, outlen), bytes(input, inlen)) };
                to_c(shake256(output, input).map_err(|_| Error::Fips202Fail))
            }
        }
    };
}

define_capi!(mlkem512, "mlkem512", "512");
define_capi!(mlkem768, "mlkem768", "768");
define_capi!(mlkem1024, "mlkem1024", "1024");
