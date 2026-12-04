// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

macro_rules! check_level {
    ($feature:literal, $module:ident, $pk:expr, $sk:expr, $ct:expr) => {
        #[cfg(feature = $feature)]
        #[test]
        fn $module() {
            use mlkem_native_sys::$module;

            assert_eq!($module::ENCAPSULATION_KEY_BYTES, $pk);
            assert_eq!($module::DECAPSULATION_KEY_BYTES, $sk);
            assert_eq!($module::CIPHERTEXT_BYTES, $ct);
            assert_eq!($module::SHARED_SECRET_BYTES, 32);
            assert_eq!($module::KEY_GENERATION_COINS_BYTES, 64);
            assert_eq!($module::ENCAPSULATION_COINS_BYTES, 32);

            #[cfg(feature = "keygen")]
            let _: unsafe extern "C" fn(*mut u8, *mut u8, *const u8) -> i32 =
                $module::keypair_derand;
            #[cfg(feature = "encapsulate")]
            let _: unsafe extern "C" fn(*mut u8, *mut u8, *const u8, *const u8) -> i32 =
                $module::enc_derand;
            #[cfg(feature = "decapsulate")]
            let _: unsafe extern "C" fn(*mut u8, *const u8, *const u8) -> i32 = $module::dec;
        }
    };
}

check_level!("mlkem512", mlkem512, 800, 1632, 768);
check_level!("mlkem768", mlkem768, 1184, 2400, 1088);
check_level!("mlkem1024", mlkem1024, 1568, 3168, 1568);
