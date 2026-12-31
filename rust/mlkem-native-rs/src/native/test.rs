// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Checks that each native function agrees with the portable one, as
//! `test/src/test_unit.c` does for the C code.

use super::*;
use crate::capability::{sys_check_capability, SysCap};
use crate::compress::*;
use crate::fips202::fips202::shake256;
use crate::params::*;
use crate::poly::*;
use crate::sampling::rej_uniform_c;
use crate::verify::Zeroize;

const NUM_RANDOM_TESTS: usize = 1000;

/// Deterministic random data, from SHAKE256 of a counter.
struct Rng(u64);

impl Rng {
    fn fill(&mut self, out: &mut [u8]) {
        self.0 += 1;
        let _ = shake256(out, &self.0.to_le_bytes());
    }

    fn bytes<const N: usize>(&mut self) -> [u8; N] {
        let mut r = [0; N];
        self.fill(&mut r);
        r
    }

    /// A polynomial with coefficients in `min..max`.
    fn poly(&mut self, min: i32, max: i32) -> Poly {
        let b: [u8; 2 * MLKEM_N] = self.bytes();
        Poly {
            coeffs: core::array::from_fn(|i| {
                let x = i32::from(u16::from_le_bytes([b[2 * i], b[2 * i + 1]]));
                (min + x % (max - min)) as i16
            }),
        }
    }
}

fn copy(p: &Poly) -> Poly {
    Poly { coeffs: p.coeffs }
}

/// The unsigned canonical coefficients, as not all outputs are canonical.
fn canonical(p: &Poly) -> [i16; MLKEM_N] {
    p.coeffs.map(|x| i32::from(x).rem_euclid(MLKEM_Q) as i16)
}

fn custom_order(mut p: Poly) -> Poly {
    if USE_NATIVE_NTT_CUSTOM_ORDER {
        poly_permute_bitrev_to_custom(&mut p.coeffs);
    }
    p
}

const ANY: (i32, i32) = (i16::MIN as i32, i16::MAX as i32 + 1);

/// Whether the CPU has the features that all assembly here needs. If not, the
/// native functions return `Fallback`, and there is nothing to compare.
fn have_cpu() -> bool {
    sys_check_capability(if cfg!(target_arch = "x86_64") {
        SysCap::X86_64Avx2
    } else {
        SysCap::Aarch64Neon
    })
}

fn run(mut check: impl FnMut(&mut Rng)) {
    if !have_cpu() {
        return;
    }
    let mut rng = Rng(0);
    for _ in 0..NUM_RANDOM_TESTS {
        check(&mut rng);
    }
}

#[track_caller]
fn assert_success(ret: NativeResult) {
    assert_eq!(ret, NativeResult::Success);
}

#[test]
fn ntt() {
    run(|rng| {
        let mut a = rng.poly(1 - MLKEM_Q, MLKEM_Q);
        let mut b = copy(&a);
        assert_success(ntt_native(&mut a.coeffs));
        poly_ntt_c(&mut b);
        assert_eq!(canonical(&a), canonical(&custom_order(b)));
        assert!(a.coeffs.iter().all(|&x| i32::from(x).abs() < NTT_BOUND));
    });
}

#[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
#[test]
fn intt() {
    if !have_cpu() {
        return;
    }
    let check = |b: &mut Poly| {
        let mut a = custom_order(copy(b));
        assert_success(intt_native(&mut a.coeffs));
        poly_invntt_tomont_c(b);
        assert_eq!(canonical(&a), canonical(b));
        assert!(a.coeffs.iter().all(|&x| i32::from(x).abs() < INVNTT_BOUND));
    };
    run(|rng| check(&mut rng.poly(ANY.0, ANY.1)));
    // The most prone to overflow; see test_unit.c.
    for x in i16::MIN..=i16::MAX {
        check(&mut Poly {
            coeffs: [x; MLKEM_N],
        });
    }
}

#[test]
fn reduce() {
    run(|rng| {
        let mut a = rng.poly(ANY.0, ANY.1);
        let mut b = copy(&a);
        assert_success(poly_reduce_native(&mut a.coeffs));
        poly_reduce_c(&mut b);
        assert_eq!(a.coeffs, b.coeffs);
    });
}

#[cfg(feature = "keygen")]
#[test]
fn tomont() {
    run(|rng| {
        let mut a = rng.poly(ANY.0, ANY.1);
        let mut b = copy(&a);
        assert_success(poly_tomont_native(&mut a.coeffs));
        poly_tomont_c(&mut b);
        assert_eq!(canonical(&a), canonical(&b));
        assert!(a.coeffs.iter().all(|&x| i32::from(x).abs() < MLKEM_Q));
    });
}

#[cfg(any(feature = "keygen", feature = "encapsulate"))]
#[test]
fn tobytes() {
    run(|rng| {
        let b = rng.poly(0, MLKEM_Q);
        let (mut x, mut y) = ([0; MLKEM_POLYBYTES], [0; MLKEM_POLYBYTES]);
        poly_tobytes_c(&mut y, &b);
        assert_success(poly_tobytes_native(&mut x, &custom_order(b).coeffs));
        assert_eq!(x, y);
    });
}

#[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
#[test]
fn frombytes() {
    run(|rng| {
        let x = rng.bytes();
        let (mut a, mut b) = (Poly::ZERO, Poly::ZERO);
        assert_success(poly_frombytes_native(&mut a.coeffs, &x));
        poly_frombytes_c(&mut b, &x);
        assert_eq!(a.coeffs, custom_order(b).coeffs);
    });
}

/// Checks the mulcache and the base multiplication, since the format of the
/// mulcache is up to the backend.
macro_rules! test_basemul {
    ($($feature:literal $level:ident $name:ident;)*) => {$(
        #[cfg(feature = $feature)]
        #[test]
        fn $level() {
            use crate::$level::poly_k::*;
            run(|rng| {
                let mut v = || Polyvec {
                    vec: core::array::from_fn(|_| rng.poly(0, MLKEM_UINT12_LIMIT)),
                };
                let (a, b) = (v(), v());
                let mut cache = PolyvecMulcache::ZERO;
                let (mut x, mut y) = (Poly::ZERO, Poly::ZERO);
                for (c, p) in cache.vec.iter_mut().zip(&b.vec) {
                    poly_mulcache_compute_c(c, p);
                }
                polyvec_basemul_acc_montgomery_cached_c(&mut y, &a, &b, &cache);

                let (a, b) = (a.vec.map(custom_order), b.vec.map(custom_order));
                for (c, p) in cache.vec.iter_mut().zip(&b) {
                    assert_success(poly_mulcache_compute_native(&mut c.coeffs, &p.coeffs));
                }
                assert_success($name(&mut x.coeffs, &a, &b, &cache.vec));
                assert_eq!(canonical(&x), canonical(&custom_order(y)));
            });
        }
    )*};
}
test_basemul! {
    "mlkem512" mlkem512 polyvec_basemul_acc_montgomery_cached_k2_native;
    "mlkem768" mlkem768 polyvec_basemul_acc_montgomery_cached_k3_native;
    "mlkem1024" mlkem1024 polyvec_basemul_acc_montgomery_cached_k4_native;
}

#[test]
fn rej_uniform() {
    run(|rng| {
        // Few and many rejections: a mask makes small values more likely.
        for (len, mask) in [(504, 0xff), (504, 0xef), (24, 0xff), (0, 0xff)] {
            let mut buf: [u8; 504] = rng.bytes();
            buf.iter_mut().for_each(|x| *x &= mask);
            let (mut a, mut b) = (Poly::ZERO, Poly::ZERO);
            let n = rej_uniform_native(&mut a.coeffs, MLKEM_N, &buf[..len]).unwrap();
            assert_eq!(n, rej_uniform_c(&mut b.coeffs, MLKEM_N, 0, &buf[..len]));
            assert_eq!(a.coeffs[..n], b.coeffs[..n]);
        }
    });
    // Unsupported lengths, or no CPU support
    let mut r = Poly::ZERO;
    assert_eq!(rej_uniform_native(&mut r.coeffs, MLKEM_N, &[0; 3]), None);
    assert_eq!(rej_uniform_native(&mut r.coeffs, 1, &[0; 24]), None);
}

macro_rules! test_compress {
    ($($cfg:meta, $name:ident:
       $compress_native:ident $compress_c:ident $decompress_native:ident $decompress_c:ident;)*) => {$(
        #[cfg(all($cfg, feature = "encapsulate", feature = "decapsulate"))]
        #[test]
        fn $name() {
            if !have_cpu() {
                return;
            }
            // Every coefficient at every position modulo 16
            for start in 0..MLKEM_Q {
                let p = Poly {
                    coeffs: core::array::from_fn(|i| ((start + i as i32) % MLKEM_Q) as i16),
                };
                let (mut x, mut y) = (Zeroize::ZERO, Zeroize::ZERO);
                assert_success($compress_native(&mut x, &p.coeffs));
                $compress_c(&mut y, &p);
                assert_eq!(x, y);
            }
            run(|rng| {
                let x = rng.bytes();
                let (mut a, mut b) = (Poly::ZERO, Poly::ZERO);
                assert_success($decompress_native(&mut a.coeffs, &x));
                $decompress_c(&mut b, &x);
                assert_eq!(a.coeffs, b.coeffs);
            });
        }
    )*};
}
test_compress! {
    any(feature = "mlkem512", feature = "mlkem768"), d4: poly_compress_d4_native
        poly_compress_d4_c poly_decompress_d4_native poly_decompress_d4_c;
    any(feature = "mlkem512", feature = "mlkem768"), d10: poly_compress_d10_native
        poly_compress_d10_c poly_decompress_d10_native poly_decompress_d10_c;
    feature = "mlkem1024", d5: poly_compress_d5_native
        poly_compress_d5_c poly_decompress_d5_native poly_decompress_d5_c;
    feature = "mlkem1024", d11: poly_compress_d11_native
        poly_compress_d11_c poly_decompress_d11_native poly_decompress_d11_c;
}
