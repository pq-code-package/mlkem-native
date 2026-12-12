// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Checks each parameter set against the test vectors of the mlkem-native C
//! tests on the bare-metal QEMU `virt` machine. The startup code of the C
//! bare-metal platform, `test/baremetal/platform/aarch64-virt/` of the
//! mlkem-native repository, calls `main`; a failed check panics, and the
//! panic handler exits QEMU with status 1 through semihosting.
//!
//! On aarch64-unknown-none-softfloat, `main` first turns off the FP and
//! SIMD registers, so that any FP or SIMD instruction in the Rust or C code
//! traps and fails the test.
//!
//! On other targets, this is a stub, so that workspace-wide builds and
//! lints work on the host.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod baremetal {
    use core::ffi::{c_char, c_int};
    use core::fmt::{self, Write};

    #[allow(dead_code)]
    mod test_vectors {
        include!("../../../mlkem-native/tests/data/test_vectors.rs");
    }

    // From semihosting.c of the C bare-metal platform.
    extern "C" {
        fn _write(fd: c_int, buf: *const c_char, len: c_int) -> c_int;
        fn exit(status: c_int) -> !;
    }

    /// The semihosting console.
    struct Console;

    impl Write for Console {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            for chunk in text.as_bytes().chunks(4096) {
                // SAFETY: `chunk` is valid for `chunk.len()` bytes, which
                // fit in a `c_int`.
                unsafe { _write(2, chunk.as_ptr().cast(), chunk.len() as c_int) };
            }
            Ok(())
        }
    }

    #[panic_handler]
    fn panic(info: &core::panic::PanicInfo<'_>) -> ! {
        let _ = writeln!(Console, "FAIL: {info}");
        // SAFETY: `exit` stops QEMU.
        unsafe { exit(1) }
    }

    /// Makes every FP and SIMD instruction trap, from EL1 and EL0.
    #[cfg(not(target_feature = "neon"))]
    fn disable_fp() {
        // SAFETY: clearing CPACR_EL1, and with it FPEN, changes nothing but
        // whether FP and SIMD instructions trap.
        unsafe { core::arch::asm!("msr cpacr_el1, xzr", "isb", options(nostack)) };
    }

    #[cfg(target_feature = "neon")]
    fn disable_fp() {}

    macro_rules! check_level {
        ($level:ident) => {{
            use mlkem_native::$level;
            use test_vectors::$level as expected;

            let (public_key, secret_key) =
                $level::keypair_derand(&test_vectors::KEYPAIR_COINS).unwrap();
            assert_eq!(public_key.as_bytes(), &expected::PK);
            assert_eq!(secret_key.as_bytes(), &expected::SK);
            $level::validate_public_key(&public_key).unwrap();
            $level::validate_secret_key(&secret_key).unwrap();

            let (ciphertext, sender_secret) =
                $level::encapsulate_derand(&public_key, &test_vectors::ENCAPSULATION_COINS)
                    .unwrap();
            assert_eq!(ciphertext.as_bytes(), &expected::CT);
            assert_eq!(sender_secret.as_bytes(), &expected::SS);

            let receiver_secret = $level::decapsulate(&secret_key, &ciphertext).unwrap();
            assert_eq!(receiver_secret.as_bytes(), &expected::SS);

            // A modified ciphertext gives the implicit-rejection key.
            let mut modified = expected::CT;
            modified[0] ^= 1;
            let rejection_secret =
                $level::decapsulate(&secret_key, &$level::Ciphertext::from_bytes(modified))
                    .unwrap();
            assert_eq!(rejection_secret.as_bytes(), &expected::REJECTION_SS);

            // Again through the `_into` functions, into values at odd
            // addresses: the Rust types have alignment 1, so the C code
            // must not assume more.
            #[repr(C, align(16))]
            struct Slots {
                _pad: u8,
                coins: [u8; $level::KEYPAIR_COINS_BYTES],
                public_key: $level::PublicKey,
                secret_key: $level::SecretKey,
                ciphertext: $level::Ciphertext,
                shared_secret: $level::SharedSecret,
            }
            let mut slots = Slots {
                _pad: 0,
                coins: test_vectors::KEYPAIR_COINS,
                public_key: $level::PublicKey::zeroed(),
                secret_key: $level::SecretKey::zeroed(),
                ciphertext: $level::Ciphertext::zeroed(),
                shared_secret: $level::SharedSecret::zeroed(),
            };
            for address in [
                slots.coins.as_ptr(),
                slots.public_key.as_bytes().as_ptr(),
                slots.secret_key.as_bytes().as_ptr(),
                slots.ciphertext.as_bytes().as_ptr(),
                slots.shared_secret.as_bytes().as_ptr(),
            ] {
                assert_eq!(address as usize % 2, 1);
            }
            let s = &mut slots;
            $level::keypair_derand_into(&s.coins, &mut s.public_key, &mut s.secret_key).unwrap();
            assert_eq!(s.public_key.as_bytes(), &expected::PK);
            assert_eq!(s.secret_key.as_bytes(), &expected::SK);
            $level::validate_public_key(&s.public_key).unwrap();
            $level::validate_secret_key(&s.secret_key).unwrap();
            $level::encapsulate_derand_into(
                &s.public_key,
                &test_vectors::ENCAPSULATION_COINS,
                &mut s.ciphertext,
                &mut s.shared_secret,
            )
            .unwrap();
            assert_eq!(s.ciphertext.as_bytes(), &expected::CT);
            assert_eq!(s.shared_secret.as_bytes(), &expected::SS);
            s.shared_secret = $level::SharedSecret::zeroed();
            s.secret_key.copy_from_slice(&expected::SK).unwrap();
            $level::decapsulate_into(&s.secret_key, &s.ciphertext, &mut s.shared_secret).unwrap();
            assert_eq!(s.shared_secret.as_bytes(), &expected::SS);

            let _ = writeln!(Console, "{}: OK", stringify!($level));
        }};
    }

    #[no_mangle]
    extern "C" fn main(_argc: c_int, _argv: *const *const c_char) -> c_int {
        disable_fp();
        check_level!(mlkem512);
        check_level!(mlkem768);
        check_level!(mlkem1024);
        let _ = writeln!(Console, "All good!");
        0
    }
}

#[cfg(not(all(target_arch = "aarch64", target_os = "none")))]
fn main() {
    eprintln!("baremetal-mlkem runs only on aarch64-unknown-none-softfloat, in QEMU");
    std::process::exit(1);
}
