// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Mirrors `mlkem/src/native/x86_64/meta.h`.

mod arith_native_x86_64;

use super::asm::{native_fn, polyvec, polyvec_mulcache, AsmArg};
#[allow(unused_imports)]
pub(crate) use super::default::*;
use super::NativeResult;
use crate::capability::{sys_check_capability, SysCap};
use crate::params::*;
use crate::poly::{Poly, PolyMulcache};
use arith_native_x86_64::*;
#[cfg(verus_only)]
use vstd::prelude::*;

#[verus_verify]
pub(crate) const USE_NATIVE_NTT_CUSTOM_ORDER: bool = true;

#[inline]
pub(crate) fn poly_permute_bitrev_to_custom(data: &mut [i16; MLKEM_N]) {
    if sys_check_capability(SysCap::X86_64Avx2) {
        data.check_aligned();
        // SAFETY: as for `native_fn!`.
        unsafe { nttunpack_avx2_asm(data) }
    }
}

#[inline]
pub(crate) fn rej_uniform_native(r: &mut [i16; MLKEM_N], len: usize, buf: &[u8]) -> Option<usize> {
    if !sys_check_capability(SysCap::X86_64Avx2) || len != MLKEM_N || buf.len() % 12 != 0 {
        return None;
    }
    // SAFETY: as for `native_fn!`; the assembly reads the `buf.len()` bytes of
    // `buf`, a multiple of 12, and needs no alignment.
    let n =
        unsafe { rej_uniform_avx2_asm(r, buf.as_ptr(), buf.len() as u64, &REJ_UNIFORM_TABLE.0) };
    Some(n as usize)
}

native_fn! {
    [X86_64Avx2]
    fn ntt_native(data: &mut [i16; MLKEM_N]) = ntt_avx2_asm(data, &QDATA.0);

    #[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
    [X86_64Avx2]
    fn intt_native(data: &mut [i16; MLKEM_N]) = invntt_avx2_asm(data, &QDATA.0);

    [X86_64Avx2]
    fn poly_reduce_native(data: &mut [i16; MLKEM_N]) = reduce_avx2_asm(data);

    #[cfg(feature = "keygen")]
    [X86_64Avx2]
    fn poly_tomont_native(data: &mut [i16; MLKEM_N]) = tomont_avx2_asm(data);

    [X86_64Avx2]
    fn poly_mulcache_compute_native(x: &mut [i16; MLKEM_N / 2], y: &[i16; MLKEM_N]) =
        poly_mulcache_compute_avx2_asm(x, y, &QDATA.0);

    #[cfg(feature = "mlkem512")]
    [X86_64Avx2]
    fn polyvec_basemul_acc_montgomery_cached_k2_native(
        r: &mut [i16; MLKEM_N], a: &[Poly; 2], b: &[Poly; 2], b_cache: &[PolyMulcache; 2]
    ) = polyvec_basemul_acc_montgomery_cached_k2_avx2_asm(
        r, polyvec(a), polyvec(b), polyvec_mulcache(b_cache)
    );

    #[cfg(feature = "mlkem768")]
    [X86_64Avx2]
    fn polyvec_basemul_acc_montgomery_cached_k3_native(
        r: &mut [i16; MLKEM_N], a: &[Poly; 3], b: &[Poly; 3], b_cache: &[PolyMulcache; 3]
    ) = polyvec_basemul_acc_montgomery_cached_k3_avx2_asm(
        r, polyvec(a), polyvec(b), polyvec_mulcache(b_cache)
    );

    #[cfg(feature = "mlkem1024")]
    [X86_64Avx2]
    fn polyvec_basemul_acc_montgomery_cached_k4_native(
        r: &mut [i16; MLKEM_N], a: &[Poly; 4], b: &[Poly; 4], b_cache: &[PolyMulcache; 4]
    ) = polyvec_basemul_acc_montgomery_cached_k4_avx2_asm(
        r, polyvec(a), polyvec(b), polyvec_mulcache(b_cache)
    );

    #[cfg(any(feature = "keygen", feature = "encapsulate"))]
    [X86_64Avx2]
    fn poly_tobytes_native(r: &mut [u8; MLKEM_POLYBYTES], a: &[i16; MLKEM_N]) = ntttobytes_avx2_asm(r, a);

    #[cfg(any(feature = "encapsulate", feature = "decapsulate"))]
    [X86_64Avx2]
    fn poly_frombytes_native(r: &mut [i16; MLKEM_N], a: &[u8; MLKEM_POLYBYTES]) = nttfrombytes_avx2_asm(r, a);

    #[cfg(all(any(feature = "encapsulate", feature = "decapsulate"), any(feature = "mlkem512", feature = "mlkem768")))]
    [X86_64Avx2]
    fn poly_compress_d4_native(
        r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D4], a: &[i16; MLKEM_N]
    ) = poly_compress_d4_avx2_asm(r, a, &COMPRESS_D4_DATA.0);

    #[cfg(all(feature = "decapsulate", any(feature = "mlkem512", feature = "mlkem768")))]
    [X86_64Avx2]
    fn poly_decompress_d4_native(
        r: &mut [i16; MLKEM_N], a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D4]
    ) = poly_decompress_d4_avx2_asm(r, a, &DECOMPRESS_D4_DATA.0);

    #[cfg(all(any(feature = "encapsulate", feature = "decapsulate"), any(feature = "mlkem512", feature = "mlkem768")))]
    [X86_64Avx2]
    fn poly_compress_d10_native(
        r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D10], a: &[i16; MLKEM_N]
    ) = poly_compress_d10_avx2_asm(r, a, &COMPRESS_D10_DATA.0);

    #[cfg(all(feature = "decapsulate", any(feature = "mlkem512", feature = "mlkem768")))]
    [X86_64Avx2]
    fn poly_decompress_d10_native(
        r: &mut [i16; MLKEM_N], a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D10]
    ) = poly_decompress_d10_avx2_asm(r, a, &DECOMPRESS_D10_DATA.0);

    #[cfg(all(any(feature = "encapsulate", feature = "decapsulate"), feature = "mlkem1024"))]
    [X86_64Avx2]
    fn poly_compress_d5_native(
        r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D5], a: &[i16; MLKEM_N]
    ) = poly_compress_d5_avx2_asm(r, a, &COMPRESS_D5_DATA.0);

    #[cfg(all(feature = "decapsulate", feature = "mlkem1024"))]
    [X86_64Avx2]
    fn poly_decompress_d5_native(
        r: &mut [i16; MLKEM_N], a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D5]
    ) = poly_decompress_d5_avx2_asm(r, a, &DECOMPRESS_D5_DATA.0);

    #[cfg(all(any(feature = "encapsulate", feature = "decapsulate"), feature = "mlkem1024"))]
    [X86_64Avx2]
    fn poly_compress_d11_native(
        r: &mut [u8; MLKEM_POLYCOMPRESSEDBYTES_D11], a: &[i16; MLKEM_N]
    ) = poly_compress_d11_avx2_asm(r, a, &COMPRESS_D11_DATA.0);

    #[cfg(all(feature = "decapsulate", feature = "mlkem1024"))]
    [X86_64Avx2]
    fn poly_decompress_d11_native(
        r: &mut [i16; MLKEM_N], a: &[u8; MLKEM_POLYCOMPRESSEDBYTES_D11]
    ) = poly_decompress_d11_avx2_asm(r, a, &DECOMPRESS_D11_DATA.0);
}
