// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Mirrors `mlkem/src/native/aarch64/meta.h`.

mod arith_native_aarch64;

use super::asm::{native_fn, polyvec, polyvec_mulcache, AsmArg};
#[allow(unused_imports)]
pub(crate) use super::default::*;
use super::NativeResult;
use crate::capability::{sys_check_capability, SysCap};
use crate::params::*;
use crate::poly::{Poly, PolyMulcache};
use arith_native_aarch64::*;

#[inline]
pub(crate) fn rej_uniform_native(r: &mut [i16; MLKEM_N], len: usize, buf: &[u8]) -> Option<usize> {
    if !sys_check_capability(SysCap::Aarch64Neon) || len != MLKEM_N || buf.len() % 24 != 0 {
        return None;
    }
    // SAFETY: as for `native_fn!`; the assembly reads the `buf.len()` bytes of
    // `buf`, a multiple of 24, and needs no alignment.
    let n =
        unsafe { rej_uniform_aarch64_asm(r, buf.as_ptr(), buf.len() as u64, &REJ_UNIFORM_TABLE.0) };
    Some(n as usize)
}

native_fn! {
    [Aarch64Neon]
    fn ntt_native(data: &mut [i16; MLKEM_N]) = ntt_aarch64_asm(
        data, &AARCH64_NTT_ZETAS_LAYER12345.0, &AARCH64_NTT_ZETAS_LAYER67.0
    );

    #[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
    [Aarch64Neon]
    fn intt_native(data: &mut [i16; MLKEM_N]) = intt_aarch64_asm(
        data, &AARCH64_INVNTT_ZETAS_LAYER12345.0, &AARCH64_INVNTT_ZETAS_LAYER67.0
    );

    [Aarch64Neon]
    fn poly_reduce_native(data: &mut [i16; MLKEM_N]) = poly_reduce_aarch64_asm(data);

    #[cfg(feature = "keygen")]
    [Aarch64Neon]
    fn poly_tomont_native(data: &mut [i16; MLKEM_N]) = poly_tomont_aarch64_asm(data);

    [Aarch64Neon]
    fn poly_mulcache_compute_native(x: &mut [i16; MLKEM_N / 2], y: &[i16; MLKEM_N]) =
        poly_mulcache_compute_aarch64_asm(
            x, y, &AARCH64_ZETAS_MULCACHE_NATIVE.0, &AARCH64_ZETAS_MULCACHE_TWISTED_NATIVE.0
        );

    #[cfg(feature = "mlkem512")]
    [Aarch64Neon]
    fn polyvec_basemul_acc_montgomery_cached_k2_native(
        r: &mut [i16; MLKEM_N], a: &[Poly; 2], b: &[Poly; 2], b_cache: &[PolyMulcache; 2]
    ) = polyvec_basemul_acc_montgomery_cached_k2_aarch64_asm(
        r, polyvec(a), polyvec(b), polyvec_mulcache(b_cache)
    );

    #[cfg(feature = "mlkem768")]
    [Aarch64Neon]
    fn polyvec_basemul_acc_montgomery_cached_k3_native(
        r: &mut [i16; MLKEM_N], a: &[Poly; 3], b: &[Poly; 3], b_cache: &[PolyMulcache; 3]
    ) = polyvec_basemul_acc_montgomery_cached_k3_aarch64_asm(
        r, polyvec(a), polyvec(b), polyvec_mulcache(b_cache)
    );

    #[cfg(feature = "mlkem1024")]
    [Aarch64Neon]
    fn polyvec_basemul_acc_montgomery_cached_k4_native(
        r: &mut [i16; MLKEM_N], a: &[Poly; 4], b: &[Poly; 4], b_cache: &[PolyMulcache; 4]
    ) = polyvec_basemul_acc_montgomery_cached_k4_aarch64_asm(
        r, polyvec(a), polyvec(b), polyvec_mulcache(b_cache)
    );

    #[cfg(any(feature = "keygen", feature = "encapsulate"))]
    [Aarch64Neon]
    fn poly_tobytes_native(r: &mut [u8; MLKEM_POLYBYTES], a: &[i16; MLKEM_N]) = poly_tobytes_aarch64_asm(r, a);

    #[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
    [Aarch64Neon]
    fn poly_frombytes_native(r: &mut [i16; MLKEM_N], a: &[u8; MLKEM_POLYBYTES]) = poly_frombytes_aarch64_asm(r, a);

    #[cfg(all(any(feature = "encapsulate", feature = "decapsulate"), any(feature = "mlkem512", feature = "mlkem768")))]
    [Aarch64Neon]
    fn poly_compress_d4_native(
        r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D4], a: &[i16; MLKEM_N]
    ) = poly_compress_d4_aarch64_asm(r, a);

    #[cfg(all(feature = "decapsulate", any(feature = "mlkem512", feature = "mlkem768")))]
    [Aarch64Neon]
    fn poly_decompress_d4_native(
        r: &mut [i16; MLKEM_N], a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D4]
    ) = poly_decompress_d4_aarch64_asm(r, a, &AARCH64_DECOMPRESS_D4_TABLE.0);

    #[cfg(all(any(feature = "encapsulate", feature = "decapsulate"), any(feature = "mlkem512", feature = "mlkem768")))]
    [Aarch64Neon]
    fn poly_compress_d10_native(
        r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D10], a: &[i16; MLKEM_N]
    ) = poly_compress_d10_aarch64_asm(r, a);

    #[cfg(all(feature = "decapsulate", any(feature = "mlkem512", feature = "mlkem768")))]
    [Aarch64Neon]
    fn poly_decompress_d10_native(
        r: &mut [i16; MLKEM_N], a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D10]
    ) = poly_decompress_d10_aarch64_asm(r, a, &AARCH64_DECOMPRESS_D10_TABLE.0);

    #[cfg(all(any(feature = "encapsulate", feature = "decapsulate"), feature = "mlkem1024"))]
    [Aarch64Neon]
    fn poly_compress_d5_native(
        r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D5], a: &[i16; MLKEM_N]
    ) = poly_compress_d5_aarch64_asm(r, a, &AARCH64_COMPRESS_D5_TABLE.0);

    #[cfg(all(feature = "decapsulate", feature = "mlkem1024"))]
    [Aarch64Neon]
    fn poly_decompress_d5_native(
        r: &mut [i16; MLKEM_N], a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D5]
    ) = poly_decompress_d5_aarch64_asm(r, a, &AARCH64_DECOMPRESS_D5_TABLE.0);

    #[cfg(all(any(feature = "encapsulate", feature = "decapsulate"), feature = "mlkem1024"))]
    [Aarch64Neon]
    fn poly_compress_d11_native(
        r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D11], a: &[i16; MLKEM_N]
    ) = poly_compress_d11_aarch64_asm(r, a);

    #[cfg(all(feature = "decapsulate", feature = "mlkem1024"))]
    [Aarch64Neon]
    fn poly_decompress_d11_native(
        r: &mut [i16; MLKEM_N], a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D11]
    ) = poly_decompress_d11_aarch64_asm(r, a, &AARCH64_DECOMPRESS_D11_TABLE.0);
}
