// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Safe low-level bindings: one function per C function, taking references
//! and returning the raw mlkem-native result code.
//!
//! The CBMC contracts of the C functions in `mlkem/src/kem.h` of the
//! mlkem-native repository require each array argument to be valid for the
//! size of its parameter and to be disjoint from the other arrays. A
//! reference to an array of that size gives the first. Rust's borrow rules
//! keep a `&mut` apart from every other reference, but two `&` may overlap.
//! Overlapping inputs are safe to the best of our knowledge, but the CBMC
//! proofs do not cover them, so where C reads two arrays, the smaller one is
//! passed as a local copy, to stay within the contract.

macro_rules! define_low_level {
    ($module:ident) => {
        pub(crate) mod $module {
            use core::ffi::c_int;
            use core::ptr;
            #[allow(unused_imports)]
            use mlkem_native_sys::$module::{
                CIPHERTEXT_BYTES, ENCAPSULATION_COINS_BYTES, KEYPAIR_COINS_BYTES, PUBLIC_KEY_BYTES,
                SECRET_KEY_BYTES, SHARED_SECRET_BYTES,
            };
            #[cfg(feature = "encapsulate")]
            use zeroize::Zeroize;

            /// `mlk_kem_check_pk`.
            #[cfg(feature = "encapsulate")]
            pub(crate) fn check_pk(pk: &[u8; PUBLIC_KEY_BYTES]) -> c_int {
                // SAFETY: `pk` is an array of the size C expects.
                unsafe { mlkem_native_sys::$module::check_pk(ptr::from_ref(pk)) }
            }

            /// `mlk_kem_check_sk`.
            #[cfg(feature = "decapsulate")]
            pub(crate) fn check_sk(sk: &[u8; SECRET_KEY_BYTES]) -> c_int {
                // SAFETY: `sk` is an array of the size C expects.
                unsafe { mlkem_native_sys::$module::check_sk(ptr::from_ref(sk)) }
            }

            /// `mlk_kem_keypair_derand`.
            #[cfg(feature = "keygen")]
            pub(crate) fn keypair_derand(
                pk: &mut [u8; PUBLIC_KEY_BYTES],
                sk: &mut [u8; SECRET_KEY_BYTES],
                coins: &[u8; KEYPAIR_COINS_BYTES],
            ) -> c_int {
                // SAFETY: each argument is an array of the size C expects. `pk`
                // and `sk` are mutable borrows, so no two arrays overlap.
                unsafe {
                    mlkem_native_sys::$module::keypair_derand(
                        ptr::from_mut(pk),
                        ptr::from_mut(sk),
                        ptr::from_ref(coins),
                    )
                }
            }

            /// `mlk_kem_enc_derand`.
            #[cfg(feature = "encapsulate")]
            pub(crate) fn enc_derand(
                ct: &mut [u8; CIPHERTEXT_BYTES],
                ss: &mut [u8; SHARED_SECRET_BYTES],
                pk: &[u8; PUBLIC_KEY_BYTES],
                coins: &[u8; ENCAPSULATION_COINS_BYTES],
            ) -> c_int {
                // `pk` and `coins` may overlap. That is safe to the best of our
                // knowledge, but the CBMC contract requires disjoint arrays,
                // and the proofs do not cover overlapping ones. Pass a copy of
                // the smaller one, `coins`, to stay within the contract. The
                // copy is zeroized after the call.
                let mut coins = *coins;
                // SAFETY: each argument is an array of the size C expects. `ct`
                // and `ss` are mutable borrows and `coins` is a local, so no two
                // arrays overlap, as the CBMC contract requires.
                let result = unsafe {
                    mlkem_native_sys::$module::enc_derand(
                        ptr::from_mut(ct),
                        ptr::from_mut(ss),
                        ptr::from_ref(pk),
                        ptr::from_ref(&coins),
                    )
                };
                coins.zeroize();
                result
            }

            /// `mlk_kem_dec`.
            #[cfg(feature = "decapsulate")]
            pub(crate) fn dec(
                ss: &mut [u8; SHARED_SECRET_BYTES],
                ct: &[u8; CIPHERTEXT_BYTES],
                sk: &[u8; SECRET_KEY_BYTES],
            ) -> c_int {
                // `ct` and `sk` may overlap. As above, that is safe to the best
                // of our knowledge, but outside the CBMC contract, so pass a
                // copy of the smaller one, `ct`. It is public, so the copy
                // needs no zeroization.
                let ct = *ct;
                // SAFETY: each argument is an array of the size C expects. `ss`
                // is a mutable borrow and `ct` is a local, so no two arrays
                // overlap, as the CBMC contract requires.
                unsafe {
                    mlkem_native_sys::$module::dec(
                        ptr::from_mut(ss),
                        ptr::from_ref(&ct),
                        ptr::from_ref(sk),
                    )
                }
            }
        }
    };
}

#[cfg(feature = "mlkem512")]
define_low_level!(mlkem512);
#[cfg(feature = "mlkem768")]
define_low_level!(mlkem768);
#[cfg(feature = "mlkem1024")]
define_low_level!(mlkem1024);
