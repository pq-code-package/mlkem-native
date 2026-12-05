// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Safe low-level bindings: one function per C function, taking references
//! and returning the raw mlkem-native result code.
//!
//! Each function turns its references into pointers and permissions with the
//! helpers in `ptr`, proves the contract of the trusted wrapper in `ffi`, and
//! calls it. Verus verifies every function here, so no choice of references
//! can make the call into C break its contract.

#[cfg(any(feature = "mlkem512", feature = "mlkem768", feature = "mlkem1024"))]
macro_rules! define_low_level {
    ($module:ident) => {
        pub(crate) mod $module {
            use super::super::ffi::$module as ffi;
            // A glob import, because Verus renames functions that take ghost
            // arguments and calls them under the new name.
            use super::super::ptr::*;
            use core::ffi::c_int;
            #[allow(unused_imports)]
            use mlkem_native_sys::$module::{
                CIPHERTEXT_BYTES, DECAPSULATION_KEY_BYTES, ENCAPSULATION_COINS_BYTES,
                ENCAPSULATION_KEY_BYTES, KEY_GENERATION_COINS_BYTES, SHARED_SECRET_BYTES,
            };
            #[cfg(verus_keep_ghost)]
            use vstd::prelude::*;
            #[allow(unused_imports)]
            use zeroize::Zeroize;

            /// `mlk_kem_check_pk`.
            #[cfg(feature = "encapsulate")]
            #[cfg_attr(verus_keep_ghost, verus_spec)]
            #[allow(unsafe_code)]
            pub(crate) fn check_pk(pk: &[u8; ENCAPSULATION_KEY_BYTES]) -> c_int {
                proof_with! {=> Tracked(pk_mem)}
                let pk = shared_ptr(pk);
                unsafe {
                    // SAFETY: `pk` points to the initialized public key, which
                    // C only reads.
                    proof_with! {Tracked(pk_mem)}
                    ffi::check_pk(pk)
                }
            }

            /// `mlk_kem_check_sk`.
            #[cfg(feature = "decapsulate")]
            #[cfg_attr(verus_keep_ghost, verus_spec)]
            #[allow(unsafe_code)]
            pub(crate) fn check_sk(sk: &[u8; DECAPSULATION_KEY_BYTES]) -> c_int {
                proof_with! {=> Tracked(sk_mem)}
                let sk = shared_ptr(sk);
                unsafe {
                    // SAFETY: `sk` points to the initialized secret key, which
                    // C only reads.
                    proof_with! {Tracked(sk_mem)}
                    ffi::check_sk(sk)
                }
            }

            /// `mlk_kem_keypair_derand`.
            #[cfg(feature = "keygen")]
            #[cfg_attr(verus_keep_ghost, verus_spec)]
            #[allow(unsafe_code)]
            pub(crate) fn keypair_derand(
                pk: &mut [u8; ENCAPSULATION_KEY_BYTES],
                sk: &mut [u8; DECAPSULATION_KEY_BYTES],
                coins: &[u8; KEY_GENERATION_COINS_BYTES],
            ) -> c_int {
                proof_with! {=> Tracked(mut pk_mem)}
                let pk = mut_ptr(pk);
                proof_with! {=> Tracked(mut sk_mem)}
                let sk = mut_ptr(sk);
                proof_with! {=> Tracked(coins_mem)}
                let coins = shared_ptr(coins);
                proof! {
                    pk_mem.disjoint_mut(&sk_mem);
                    pk_mem.disjoint_ref(coins_mem);
                    sk_mem.disjoint_ref(coins_mem);
                }
                unsafe {
                    // SAFETY: the outputs are exclusive borrows and so do not
                    // overlap each other or the coins.
                    proof_with! {Tracked(&mut pk_mem), Tracked(&mut sk_mem), Tracked(coins_mem)}
                    ffi::keypair_derand(pk, sk, coins)
                }
            }

            /// `mlk_kem_enc_derand`.
            #[cfg(feature = "encapsulate")]
            #[cfg_attr(verus_keep_ghost, verus_spec)]
            #[allow(unsafe_code)]
            pub(crate) fn enc_derand(
                ct: &mut [u8; CIPHERTEXT_BYTES],
                ss: &mut [u8; SHARED_SECRET_BYTES],
                pk: &[u8; ENCAPSULATION_KEY_BYTES],
                coins: &[u8; ENCAPSULATION_COINS_BYTES],
            ) -> c_int {
                // The coins may overlap the public key. C requires disjoint
                // inputs, so pass a local copy.
                let mut coins = *coins;

                proof_with! {=> Tracked(mut ct_mem)}
                let ct = mut_ptr(ct);
                proof_with! {=> Tracked(mut ss_mem)}
                let ss = mut_ptr(ss);
                proof_with! {=> Tracked(pk_mem)}
                let pk = shared_ptr(pk);
                proof_with! {=> Tracked(mut coins_mem)}
                let coins_pointer = mut_ptr(&mut coins);
                proof! {
                    ct_mem.disjoint_mut(&ss_mem);
                    ct_mem.disjoint_ref(pk_mem);
                    ct_mem.disjoint_mut(&coins_mem);
                    ss_mem.disjoint_ref(pk_mem);
                    ss_mem.disjoint_mut(&coins_mem);
                    coins_mem.disjoint_ref(pk_mem);
                }
                proof_decl! {
                    let tracked coins_ref = coins_mem.borrow();
                }
                let result = unsafe {
                    // SAFETY: the outputs and the coins copy are exclusive
                    // borrows and do not overlap the public key.
                    proof_with! {Tracked(&mut ct_mem), Tracked(&mut ss_mem), Tracked(pk_mem), Tracked(coins_ref)}
                    ffi::enc_derand(ct, ss, pk, coins_pointer)
                };
                coins.zeroize();
                result
            }

            /// `mlk_kem_dec`.
            #[cfg(feature = "decapsulate")]
            #[cfg_attr(verus_keep_ghost, verus_spec)]
            #[allow(unsafe_code)]
            pub(crate) fn dec(
                ss: &mut [u8; SHARED_SECRET_BYTES],
                ct: &[u8; CIPHERTEXT_BYTES],
                sk: &[u8; DECAPSULATION_KEY_BYTES],
            ) -> c_int {
                // The two inputs may overlap. C requires disjoint inputs, so
                // pass a local copy of the ciphertext.
                let mut ct = *ct;

                proof_with! {=> Tracked(mut ss_mem)}
                let ss = mut_ptr(ss);
                proof_with! {=> Tracked(mut ct_mem)}
                let ct_pointer = mut_ptr(&mut ct);
                proof_with! {=> Tracked(sk_mem)}
                let sk = shared_ptr(sk);
                proof! {
                    ss_mem.disjoint_mut(&ct_mem);
                    ss_mem.disjoint_ref(sk_mem);
                    ct_mem.disjoint_ref(sk_mem);
                }
                proof_decl! {
                    let tracked ct_ref = ct_mem.borrow();
                }
                let result = unsafe {
                    // SAFETY: the output and the ciphertext copy are exclusive
                    // borrows and do not overlap the secret key.
                    proof_with! {Tracked(&mut ss_mem), Tracked(ct_ref), Tracked(sk_mem)}
                    ffi::dec(ss, ct_pointer, sk)
                };
                ct.zeroize();
                result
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
