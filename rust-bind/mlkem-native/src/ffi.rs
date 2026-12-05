// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! The trusted boundary to C.
//!
//! For each parameter set, one wrapper per C function. Each wrapper's body is
//! the single native call. Its Verus specification restates the
//! `__contract__` of the matching function in `mlkem/src/kem.h`, with
//! permissions standing for `memory_no_alias`: a `BytesMut` for each region C
//! may write (`assigns`), a shared `PointsTo` for each region it only reads,
//! and pairwise disjointness of all regions. The sizes are the sys crate's
//! constants, which the C entry-point names tie to C.

#[cfg(any(feature = "mlkem512", feature = "mlkem768", feature = "mlkem1024"))]
macro_rules! define_ffi {
    ($module:ident) => {
        pub(crate) mod $module {
            #[cfg(verus_keep_ghost)]
            use super::super::proof::{ptr_is_ref, ranges_disjoint, unchanged_or_zeroized, BytesMut};
            use core::ffi::c_int;
            #[allow(unused_imports)]
            use mlkem_native_sys::$module::{
                CIPHERTEXT_BYTES, DECAPSULATION_KEY_BYTES, ENCAPSULATION_COINS_BYTES,
                ENCAPSULATION_KEY_BYTES, KEY_GENERATION_COINS_BYTES, SHARED_SECRET_BYTES,
            };
            #[allow(unused_imports)]
            use mlkem_native_sys::{
                MLK_ERR_INVALID_PK, MLK_ERR_INVALID_SK, MLK_ERR_OUT_OF_MEMORY, MLK_ERR_PCT_FAIL,
                MLK_ERR_RNG_FAIL,
            };
            #[cfg(verus_keep_ghost)]
            use vstd::prelude::*;
            #[cfg(verus_keep_ghost)]
            use vstd::raw_ptr::PointsTo;

            /// `mlk_kem_check_pk`.
            #[cfg(feature = "encapsulate")]
            #[cfg_attr(verus_keep_ghost, verus_spec(result =>
                with Tracked(pk_mem): Tracked<&PointsTo<[u8; ENCAPSULATION_KEY_BYTES]>>
                requires
                    ptr_is_ref(pk_mem, pk),
                    pk_mem.is_init(),
                ensures
                    result == 0
                        || result == MLK_ERR_INVALID_PK
                        || result == MLK_ERR_OUT_OF_MEMORY,
            ))]
            #[cfg_attr(verus_keep_ghost, verifier::external_body)]
            #[allow(unsafe_code)]
            pub(crate) unsafe fn check_pk(pk: *const u8) -> c_int {
                // SAFETY: the caller meets the C contract.
                unsafe { mlkem_native_sys::$module::check_pk(pk) }
            }

            /// `mlk_kem_check_sk`.
            #[cfg(feature = "decapsulate")]
            #[cfg_attr(verus_keep_ghost, verus_spec(result =>
                with Tracked(sk_mem): Tracked<&PointsTo<[u8; DECAPSULATION_KEY_BYTES]>>
                requires
                    ptr_is_ref(sk_mem, sk),
                    sk_mem.is_init(),
                ensures
                    result == 0
                        || result == MLK_ERR_INVALID_SK
                        || result == MLK_ERR_OUT_OF_MEMORY,
            ))]
            #[cfg_attr(verus_keep_ghost, verifier::external_body)]
            #[allow(unsafe_code)]
            pub(crate) unsafe fn check_sk(sk: *const u8) -> c_int {
                // SAFETY: the caller meets the C contract.
                unsafe { mlkem_native_sys::$module::check_sk(sk) }
            }

            /// `mlk_kem_keypair_derand`.
            #[cfg(feature = "keygen")]
            #[cfg_attr(verus_keep_ghost, verus_spec(result =>
                with Tracked(pk_mem): Tracked<&mut BytesMut<'_, ENCAPSULATION_KEY_BYTES>>,
                     Tracked(sk_mem): Tracked<&mut BytesMut<'_, DECAPSULATION_KEY_BYTES>>,
                     Tracked(coins_mem): Tracked<&PointsTo<[u8; KEY_GENERATION_COINS_BYTES]>>,
                requires
                    old(pk_mem).ptr_is(pk),
                    old(sk_mem).ptr_is(sk),
                    ptr_is_ref(coins_mem, coins),
                    old(pk_mem).contents().is_init(),
                    old(sk_mem).contents().is_init(),
                    coins_mem.is_init(),
                    ranges_disjoint(old(pk_mem).addr(), ENCAPSULATION_KEY_BYTES, old(sk_mem).addr(), DECAPSULATION_KEY_BYTES),
                    ranges_disjoint(old(pk_mem).addr(), ENCAPSULATION_KEY_BYTES, coins_mem.ptr()@.addr, KEY_GENERATION_COINS_BYTES),
                    ranges_disjoint(old(sk_mem).addr(), DECAPSULATION_KEY_BYTES, coins_mem.ptr()@.addr, KEY_GENERATION_COINS_BYTES),
                ensures
                    final(pk_mem).addr() == old(pk_mem).addr(),
                    final(sk_mem).addr() == old(sk_mem).addr(),
                    final(pk_mem).contents().is_init(),
                    final(sk_mem).contents().is_init(),
                    result == 0
                        || result == MLK_ERR_PCT_FAIL
                        || result == MLK_ERR_OUT_OF_MEMORY
                        || result == MLK_ERR_RNG_FAIL,
                    result == 0 || unchanged_or_zeroized(old(pk_mem).contents(), final(pk_mem).contents()),
                    result == 0 || unchanged_or_zeroized(old(sk_mem).contents(), final(sk_mem).contents()),
            ))]
            #[cfg_attr(verus_keep_ghost, verifier::external_body)]
            #[allow(unsafe_code)]
            pub(crate) unsafe fn keypair_derand(pk: *mut u8, sk: *mut u8, coins: *const u8) -> c_int {
                // SAFETY: the caller meets the C contract.
                unsafe { mlkem_native_sys::$module::keypair_derand(pk, sk, coins) }
            }

            /// `mlk_kem_enc_derand`.
            #[cfg(feature = "encapsulate")]
            #[cfg_attr(verus_keep_ghost, verus_spec(result =>
                with Tracked(ct_mem): Tracked<&mut BytesMut<'_, CIPHERTEXT_BYTES>>,
                     Tracked(ss_mem): Tracked<&mut BytesMut<'_, SHARED_SECRET_BYTES>>,
                     Tracked(pk_mem): Tracked<&PointsTo<[u8; ENCAPSULATION_KEY_BYTES]>>,
                     Tracked(coins_mem): Tracked<&PointsTo<[u8; ENCAPSULATION_COINS_BYTES]>>,
                requires
                    old(ct_mem).ptr_is(ct),
                    old(ss_mem).ptr_is(ss),
                    ptr_is_ref(pk_mem, pk),
                    ptr_is_ref(coins_mem, coins),
                    old(ct_mem).contents().is_init(),
                    old(ss_mem).contents().is_init(),
                    pk_mem.is_init(),
                    coins_mem.is_init(),
                    ranges_disjoint(old(ct_mem).addr(), CIPHERTEXT_BYTES, old(ss_mem).addr(), SHARED_SECRET_BYTES),
                    ranges_disjoint(old(ct_mem).addr(), CIPHERTEXT_BYTES, pk_mem.ptr()@.addr, ENCAPSULATION_KEY_BYTES),
                    ranges_disjoint(old(ct_mem).addr(), CIPHERTEXT_BYTES, coins_mem.ptr()@.addr, ENCAPSULATION_COINS_BYTES),
                    ranges_disjoint(old(ss_mem).addr(), SHARED_SECRET_BYTES, pk_mem.ptr()@.addr, ENCAPSULATION_KEY_BYTES),
                    ranges_disjoint(old(ss_mem).addr(), SHARED_SECRET_BYTES, coins_mem.ptr()@.addr, ENCAPSULATION_COINS_BYTES),
                    ranges_disjoint(pk_mem.ptr()@.addr, ENCAPSULATION_KEY_BYTES, coins_mem.ptr()@.addr, ENCAPSULATION_COINS_BYTES),
                ensures
                    final(ct_mem).addr() == old(ct_mem).addr(),
                    final(ss_mem).addr() == old(ss_mem).addr(),
                    final(ct_mem).contents().is_init(),
                    final(ss_mem).contents().is_init(),
                    result == 0
                        || result == MLK_ERR_INVALID_PK
                        || result == MLK_ERR_OUT_OF_MEMORY,
                    result == 0 || unchanged_or_zeroized(old(ct_mem).contents(), final(ct_mem).contents()),
                    result == 0 || unchanged_or_zeroized(old(ss_mem).contents(), final(ss_mem).contents()),
            ))]
            #[cfg_attr(verus_keep_ghost, verifier::external_body)]
            #[allow(unsafe_code)]
            pub(crate) unsafe fn enc_derand(
                ct: *mut u8,
                ss: *mut u8,
                pk: *const u8,
                coins: *const u8,
            ) -> c_int {
                // SAFETY: the caller meets the C contract.
                unsafe { mlkem_native_sys::$module::enc_derand(ct, ss, pk, coins) }
            }

            /// `mlk_kem_dec`.
            #[cfg(feature = "decapsulate")]
            #[cfg_attr(verus_keep_ghost, verus_spec(result =>
                with Tracked(ss_mem): Tracked<&mut BytesMut<'_, SHARED_SECRET_BYTES>>,
                     Tracked(ct_mem): Tracked<&PointsTo<[u8; CIPHERTEXT_BYTES]>>,
                     Tracked(sk_mem): Tracked<&PointsTo<[u8; DECAPSULATION_KEY_BYTES]>>,
                requires
                    old(ss_mem).ptr_is(ss),
                    ptr_is_ref(ct_mem, ct),
                    ptr_is_ref(sk_mem, sk),
                    old(ss_mem).contents().is_init(),
                    ct_mem.is_init(),
                    sk_mem.is_init(),
                    ranges_disjoint(old(ss_mem).addr(), SHARED_SECRET_BYTES, ct_mem.ptr()@.addr, CIPHERTEXT_BYTES),
                    ranges_disjoint(old(ss_mem).addr(), SHARED_SECRET_BYTES, sk_mem.ptr()@.addr, DECAPSULATION_KEY_BYTES),
                    ranges_disjoint(ct_mem.ptr()@.addr, CIPHERTEXT_BYTES, sk_mem.ptr()@.addr, DECAPSULATION_KEY_BYTES),
                ensures
                    final(ss_mem).addr() == old(ss_mem).addr(),
                    final(ss_mem).contents().is_init(),
                    result == 0
                        || result == MLK_ERR_INVALID_SK
                        || result == MLK_ERR_OUT_OF_MEMORY,
                    result == 0 || unchanged_or_zeroized(old(ss_mem).contents(), final(ss_mem).contents()),
            ))]
            #[cfg_attr(verus_keep_ghost, verifier::external_body)]
            #[allow(unsafe_code)]
            pub(crate) unsafe fn dec(ss: *mut u8, ct: *const u8, sk: *const u8) -> c_int {
                // SAFETY: the caller meets the C contract.
                unsafe { mlkem_native_sys::$module::dec(ss, ct, sk) }
            }
        }
    };
}

#[cfg(feature = "mlkem512")]
define_ffi!(mlkem512);
#[cfg(feature = "mlkem768")]
define_ffi!(mlkem768);
#[cfg(feature = "mlkem1024")]
define_ffi!(mlkem1024);
