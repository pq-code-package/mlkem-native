// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// WARNING: This file is auto-generated from scripts/autogen
//          in the mlkem-native repository.
//          Do not modify it directly.

//! Raw declarations of the derandomized mlkem-native API, generated from
//! `mlkem/mlkem_native.h`.

#![no_std]
// docs.rs builds with `--cfg docsrs` and shows the features each item needs.
#![cfg_attr(docsrs, feature(doc_cfg))]

use core::ffi::c_int;

/// The C error code `MLK_ERR_FAIL`.
pub const MLK_ERR_FAIL: c_int = -1;
/// The C error code `MLK_ERR_OUT_OF_MEMORY`.
pub const MLK_ERR_OUT_OF_MEMORY: c_int = -2;
/// The C error code `MLK_ERR_RNG_FAIL`.
pub const MLK_ERR_RNG_FAIL: c_int = -3;
/// The C error code `MLK_ERR_INVALID_PK`.
pub const MLK_ERR_INVALID_PK: c_int = -4;
/// The C error code `MLK_ERR_INVALID_SK`.
pub const MLK_ERR_INVALID_SK: c_int = -5;
/// The C error code `MLK_ERR_PCT_FAIL`.
pub const MLK_ERR_PCT_FAIL: c_int = -6;

/// ML-KEM-512
#[cfg(feature = "mlkem512")]
pub mod mlkem512 {
    #[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
    use core::ffi::c_int;

    /// Size in bytes of an encoded public key.
    pub const PUBLIC_KEY_BYTES: usize = 800;
    /// Size in bytes of an encoded secret key.
    pub const SECRET_KEY_BYTES: usize = 1632;
    /// Size in bytes of a ciphertext.
    pub const CIPHERTEXT_BYTES: usize = 768;
    /// Size in bytes of a shared secret.
    pub const SHARED_SECRET_BYTES: usize = 32;
    /// Size in bytes of the coins of `keypair_derand`.
    pub const KEYPAIR_COINS_BYTES: usize = 64;
    /// Size in bytes of the coins of `enc_derand`.
    pub const ENCAPSULATION_COINS_BYTES: usize = 32;

    extern "C" {
        /// `keypair_derand` of `mlkem_native.h` for ML-KEM-512.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "keygen")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "512_keypair_derand")]
        pub fn keypair_derand(
            pk: *mut [u8; PUBLIC_KEY_BYTES],
            sk: *mut [u8; SECRET_KEY_BYTES],
            coins: *const [u8; KEYPAIR_COINS_BYTES],
        ) -> c_int;

        /// `enc_derand` of `mlkem_native.h` for ML-KEM-512.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "encapsulate")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "512_enc_derand")]
        pub fn enc_derand(
            ct: *mut [u8; CIPHERTEXT_BYTES],
            ss: *mut [u8; SHARED_SECRET_BYTES],
            pk: *const [u8; PUBLIC_KEY_BYTES],
            coins: *const [u8; ENCAPSULATION_COINS_BYTES],
        ) -> c_int;

        /// `dec` of `mlkem_native.h` for ML-KEM-512.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "decapsulate")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "512_dec")]
        pub fn dec(
            ss: *mut [u8; SHARED_SECRET_BYTES],
            ct: *const [u8; CIPHERTEXT_BYTES],
            sk: *const [u8; SECRET_KEY_BYTES],
        ) -> c_int;

        /// `check_pk` of `mlkem_native.h` for ML-KEM-512.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "encapsulate")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "512_check_pk")]
        pub fn check_pk(pk: *const [u8; PUBLIC_KEY_BYTES]) -> c_int;

        /// `check_sk` of `mlkem_native.h` for ML-KEM-512.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "decapsulate")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "512_check_sk")]
        pub fn check_sk(sk: *const [u8; SECRET_KEY_BYTES]) -> c_int;
    }
}

/// ML-KEM-768
#[cfg(feature = "mlkem768")]
pub mod mlkem768 {
    #[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
    use core::ffi::c_int;

    /// Size in bytes of an encoded public key.
    pub const PUBLIC_KEY_BYTES: usize = 1184;
    /// Size in bytes of an encoded secret key.
    pub const SECRET_KEY_BYTES: usize = 2400;
    /// Size in bytes of a ciphertext.
    pub const CIPHERTEXT_BYTES: usize = 1088;
    /// Size in bytes of a shared secret.
    pub const SHARED_SECRET_BYTES: usize = 32;
    /// Size in bytes of the coins of `keypair_derand`.
    pub const KEYPAIR_COINS_BYTES: usize = 64;
    /// Size in bytes of the coins of `enc_derand`.
    pub const ENCAPSULATION_COINS_BYTES: usize = 32;

    extern "C" {
        /// `keypair_derand` of `mlkem_native.h` for ML-KEM-768.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "keygen")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "768_keypair_derand")]
        pub fn keypair_derand(
            pk: *mut [u8; PUBLIC_KEY_BYTES],
            sk: *mut [u8; SECRET_KEY_BYTES],
            coins: *const [u8; KEYPAIR_COINS_BYTES],
        ) -> c_int;

        /// `enc_derand` of `mlkem_native.h` for ML-KEM-768.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "encapsulate")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "768_enc_derand")]
        pub fn enc_derand(
            ct: *mut [u8; CIPHERTEXT_BYTES],
            ss: *mut [u8; SHARED_SECRET_BYTES],
            pk: *const [u8; PUBLIC_KEY_BYTES],
            coins: *const [u8; ENCAPSULATION_COINS_BYTES],
        ) -> c_int;

        /// `dec` of `mlkem_native.h` for ML-KEM-768.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "decapsulate")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "768_dec")]
        pub fn dec(
            ss: *mut [u8; SHARED_SECRET_BYTES],
            ct: *const [u8; CIPHERTEXT_BYTES],
            sk: *const [u8; SECRET_KEY_BYTES],
        ) -> c_int;

        /// `check_pk` of `mlkem_native.h` for ML-KEM-768.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "encapsulate")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "768_check_pk")]
        pub fn check_pk(pk: *const [u8; PUBLIC_KEY_BYTES]) -> c_int;

        /// `check_sk` of `mlkem_native.h` for ML-KEM-768.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "decapsulate")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "768_check_sk")]
        pub fn check_sk(sk: *const [u8; SECRET_KEY_BYTES]) -> c_int;
    }
}

/// ML-KEM-1024
#[cfg(feature = "mlkem1024")]
pub mod mlkem1024 {
    #[cfg(any(feature = "keygen", feature = "encapsulate", feature = "decapsulate"))]
    use core::ffi::c_int;

    /// Size in bytes of an encoded public key.
    pub const PUBLIC_KEY_BYTES: usize = 1568;
    /// Size in bytes of an encoded secret key.
    pub const SECRET_KEY_BYTES: usize = 3168;
    /// Size in bytes of a ciphertext.
    pub const CIPHERTEXT_BYTES: usize = 1568;
    /// Size in bytes of a shared secret.
    pub const SHARED_SECRET_BYTES: usize = 32;
    /// Size in bytes of the coins of `keypair_derand`.
    pub const KEYPAIR_COINS_BYTES: usize = 64;
    /// Size in bytes of the coins of `enc_derand`.
    pub const ENCAPSULATION_COINS_BYTES: usize = 32;

    extern "C" {
        /// `keypair_derand` of `mlkem_native.h` for ML-KEM-1024.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "keygen")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "1024_keypair_derand")]
        pub fn keypair_derand(
            pk: *mut [u8; PUBLIC_KEY_BYTES],
            sk: *mut [u8; SECRET_KEY_BYTES],
            coins: *const [u8; KEYPAIR_COINS_BYTES],
        ) -> c_int;

        /// `enc_derand` of `mlkem_native.h` for ML-KEM-1024.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "encapsulate")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "1024_enc_derand")]
        pub fn enc_derand(
            ct: *mut [u8; CIPHERTEXT_BYTES],
            ss: *mut [u8; SHARED_SECRET_BYTES],
            pk: *const [u8; PUBLIC_KEY_BYTES],
            coins: *const [u8; ENCAPSULATION_COINS_BYTES],
        ) -> c_int;

        /// `dec` of `mlkem_native.h` for ML-KEM-1024.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "decapsulate")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "1024_dec")]
        pub fn dec(
            ss: *mut [u8; SHARED_SECRET_BYTES],
            ct: *const [u8; CIPHERTEXT_BYTES],
            sk: *const [u8; SECRET_KEY_BYTES],
        ) -> c_int;

        /// `check_pk` of `mlkem_native.h` for ML-KEM-1024.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "encapsulate")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "1024_check_pk")]
        pub fn check_pk(pk: *const [u8; PUBLIC_KEY_BYTES]) -> c_int;

        /// `check_sk` of `mlkem_native.h` for ML-KEM-1024.
        ///
        /// # Safety
        ///
        /// Each pointer must point to an initialized array of its type, valid
        /// for writes if the pointer is `*mut`, and no two arrays may overlap,
        /// as the contract of the C function in `mlkem/src/kem.h` requires.
        #[cfg(feature = "decapsulate")]
        #[link_name = concat!(env!("RUST_BIND_NAMESPACE_PREFIX"), "1024_check_sk")]
        pub fn check_sk(sk: *const [u8; SECRET_KEY_BYTES]) -> c_int;
    }
}
