// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// WARNING: This file is auto-generated from scripts/autogen
//          in the mlkem-native repository.
//          Do not modify it directly.

//! Raw declarations of the derandomized mlkem-native API, generated from
//! `mlkem/mlkem_native.h`.

#![cfg_attr(not(verus_keep_ghost), no_std)]

use core::ffi::c_int;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MLK_ERR_FAIL: c_int = -1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MLK_ERR_OUT_OF_MEMORY: c_int = -2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MLK_ERR_RNG_FAIL: c_int = -3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MLK_ERR_INVALID_PK: c_int = -4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MLK_ERR_INVALID_SK: c_int = -5;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MLK_ERR_PCT_FAIL: c_int = -6;

/// ML-KEM-512
#[cfg(feature = "mlkem512")]
pub mod mlkem512 {
    #[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
    use core::ffi::c_int;
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const ENCAPSULATION_KEY_BYTES: usize = 800;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const DECAPSULATION_KEY_BYTES: usize = 1632;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const CIPHERTEXT_BYTES: usize = 768;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const SHARED_SECRET_BYTES: usize = 32;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const KEY_GENERATION_COINS_BYTES: usize = 64;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const ENCAPSULATION_COINS_BYTES: usize = 32;

    extern "C" {
        #[cfg(feature = "keygen")]
        #[link_name = "mlkem_native_rs_mlkem512_keypair_derand"]
        pub fn keypair_derand(pk: *mut u8, sk: *mut u8, coins: *const u8) -> c_int;

        #[cfg(feature = "encapsulate")]
        #[link_name = "mlkem_native_rs_mlkem512_enc_derand"]
        pub fn enc_derand(ct: *mut u8, ss: *mut u8, pk: *const u8, coins: *const u8) -> c_int;

        #[cfg(feature = "decapsulate")]
        #[link_name = "mlkem_native_rs_mlkem512_dec"]
        pub fn dec(ss: *mut u8, ct: *const u8, sk: *const u8) -> c_int;

        #[cfg(feature = "encapsulate")]
        #[link_name = "mlkem_native_rs_mlkem512_check_pk"]
        pub fn check_pk(pk: *const u8) -> c_int;

        #[cfg(feature = "decapsulate")]
        #[link_name = "mlkem_native_rs_mlkem512_check_sk"]
        pub fn check_sk(sk: *const u8) -> c_int;
    }
}

/// ML-KEM-768
#[cfg(feature = "mlkem768")]
pub mod mlkem768 {
    #[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
    use core::ffi::c_int;
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const ENCAPSULATION_KEY_BYTES: usize = 1184;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const DECAPSULATION_KEY_BYTES: usize = 2400;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const CIPHERTEXT_BYTES: usize = 1088;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const SHARED_SECRET_BYTES: usize = 32;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const KEY_GENERATION_COINS_BYTES: usize = 64;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const ENCAPSULATION_COINS_BYTES: usize = 32;

    extern "C" {
        #[cfg(feature = "keygen")]
        #[link_name = "mlkem_native_rs_mlkem768_keypair_derand"]
        pub fn keypair_derand(pk: *mut u8, sk: *mut u8, coins: *const u8) -> c_int;

        #[cfg(feature = "encapsulate")]
        #[link_name = "mlkem_native_rs_mlkem768_enc_derand"]
        pub fn enc_derand(ct: *mut u8, ss: *mut u8, pk: *const u8, coins: *const u8) -> c_int;

        #[cfg(feature = "decapsulate")]
        #[link_name = "mlkem_native_rs_mlkem768_dec"]
        pub fn dec(ss: *mut u8, ct: *const u8, sk: *const u8) -> c_int;

        #[cfg(feature = "encapsulate")]
        #[link_name = "mlkem_native_rs_mlkem768_check_pk"]
        pub fn check_pk(pk: *const u8) -> c_int;

        #[cfg(feature = "decapsulate")]
        #[link_name = "mlkem_native_rs_mlkem768_check_sk"]
        pub fn check_sk(sk: *const u8) -> c_int;
    }
}

/// ML-KEM-1024
#[cfg(feature = "mlkem1024")]
pub mod mlkem1024 {
    #[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
    use core::ffi::c_int;
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const ENCAPSULATION_KEY_BYTES: usize = 1568;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const DECAPSULATION_KEY_BYTES: usize = 3168;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const CIPHERTEXT_BYTES: usize = 1568;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const SHARED_SECRET_BYTES: usize = 32;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const KEY_GENERATION_COINS_BYTES: usize = 64;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const ENCAPSULATION_COINS_BYTES: usize = 32;

    extern "C" {
        #[cfg(feature = "keygen")]
        #[link_name = "mlkem_native_rs_mlkem1024_keypair_derand"]
        pub fn keypair_derand(pk: *mut u8, sk: *mut u8, coins: *const u8) -> c_int;

        #[cfg(feature = "encapsulate")]
        #[link_name = "mlkem_native_rs_mlkem1024_enc_derand"]
        pub fn enc_derand(ct: *mut u8, ss: *mut u8, pk: *const u8, coins: *const u8) -> c_int;

        #[cfg(feature = "decapsulate")]
        #[link_name = "mlkem_native_rs_mlkem1024_dec"]
        pub fn dec(ss: *mut u8, ct: *const u8, sk: *const u8) -> c_int;

        #[cfg(feature = "encapsulate")]
        #[link_name = "mlkem_native_rs_mlkem1024_check_pk"]
        pub fn check_pk(pk: *const u8) -> c_int;

        #[cfg(feature = "decapsulate")]
        #[link_name = "mlkem_native_rs_mlkem1024_check_sk"]
        pub fn check_sk(sk: *const u8) -> c_int;
    }
}
