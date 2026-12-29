/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

#ifndef MLK_NATIVE_RV32IM_SRC_ARITH_NATIVE_RV32IM_H
#define MLK_NATIVE_RV32IM_SRC_ARITH_NATIVE_RV32IM_H

#include "../../../cbmc.h"
#include "../../../common.h"

#define mlk_rv32im_ntt_zetas MLK_NAMESPACE(rv32im_ntt_zetas)
#define mlk_rv32im_intt_zetas MLK_NAMESPACE(rv32im_intt_zetas)
#define mlk_rv32im_mulcache_zetas MLK_NAMESPACE(rv32im_mulcache_zetas)

/*
 * Plantard twiddle constants for the RV32-IM backend.
 *
 * Each entry is the Plantard constant c = b * q^-1 mod^+- 2^32 of a plain
 * twiddle zeta_k = 17^{bitrev_7(k)} mod q, where b = zeta_k * (-2^32) mod^+- q.
 * The forward and inverse NTT tables hold the 127 twiddles in the
 * consumption order of the 3+4 forward and 4+3 inverse NTT, respectively,
 * and the multiplication-cache table holds zeta_64, ..., zeta_127.
 */
MLK_INTERNAL_DATA_DECLARATION const int32_t mlk_rv32im_ntt_zetas[127];
#if !defined(MLK_CONFIG_NO_ENCAPS_API) || !defined(MLK_CONFIG_NO_DECAPS_API)
MLK_INTERNAL_DATA_DECLARATION const int32_t mlk_rv32im_intt_zetas[127];
#endif
MLK_INTERNAL_DATA_DECLARATION const int32_t mlk_rv32im_mulcache_zetas[64];

#define mlk_ntt_rv32im_fastmul_asm MLK_NAMESPACE(ntt_rv32im_fastmul_asm)
void mlk_ntt_rv32im_fastmul_asm(int16_t r[MLKEM_N], const int32_t zetas[127])
/* This must be kept in sync with the HOL-Light subroutine specification in
 * proofs/hol_light/riscv32/proofs/mlkem_ntt_rv32im_asm.ml. */
__contract__(
  requires(memory_no_alias(r, sizeof(int16_t) * MLKEM_N))
  requires(array_abs_bound(r, 0, MLKEM_N, MLKEM_Q))
  requires(zetas == mlk_rv32im_ntt_zetas)
  assigns(memory_slice(r, sizeof(int16_t) * MLKEM_N))
  /* The Plantard multiply has output range [-(q+1)/2, q/2), so seven CT
   * layers grow the input-q bound to q + 7*1665 = 14984 < 8*q. */
  /* This is MLK_NTT_BOUND, the exclusive output bound in the generic C and
   * native NTT contracts. */
  /* check-magic: 26632 == 8 * MLKEM_Q */
  ensures(array_abs_bound(r, 0, MLKEM_N, 26632))
);

#define mlk_intt_rv32im_fastmul_asm MLK_NAMESPACE(intt_rv32im_fastmul_asm)
void mlk_intt_rv32im_fastmul_asm(int16_t r[MLKEM_N], const int32_t zetas[127])
/* This must be kept in sync with the HOL-Light subroutine specification in
 * proofs/hol_light/riscv32/proofs/mlkem_intt_rv32im_asm.ml. */
__contract__(
  requires(memory_no_alias(r, sizeof(int16_t) * MLKEM_N))
  requires(zetas == mlk_rv32im_intt_zetas)
  assigns(memory_slice(r, sizeof(int16_t) * MLKEM_N))
  /* The final Plantard scaling has output range [-(q+1)/2, q/2). This implies
   * MLK_INVNTT_BOUND, the exclusive output bound in the generic C and
   * native inverse NTT contracts. */
  /* check-magic: 26632 == 8 * MLKEM_Q */
  ensures(array_abs_bound(r, 0, MLKEM_N, 26632))
);

#define mlk_poly_reduce_rv32im_fastmul_asm \
  MLK_NAMESPACE(poly_reduce_rv32im_fastmul_asm)
void mlk_poly_reduce_rv32im_fastmul_asm(int16_t r[MLKEM_N])
/* This must be kept in sync with the HOL-Light subroutine specification in
 * proofs/hol_light/riscv32/proofs/mlkem_poly_reduce_rv32im_asm.ml. */
__contract__(
  requires(memory_no_alias(r, sizeof(int16_t) * MLKEM_N))
  assigns(memory_slice(r, sizeof(int16_t) * MLKEM_N))
  ensures(array_bound(r, 0, MLKEM_N, 0, MLKEM_Q))
);

#define mlk_poly_tomont_rv32im_fastmul_asm \
  MLK_NAMESPACE(poly_tomont_rv32im_fastmul_asm)
void mlk_poly_tomont_rv32im_fastmul_asm(int16_t r[MLKEM_N])
/* This must be kept in sync with the HOL-Light subroutine specification in
 * proofs/hol_light/riscv32/proofs/mlkem_poly_tomont_rv32im_asm.ml. */
__contract__(
  requires(memory_no_alias(r, sizeof(int16_t) * MLKEM_N))
  assigns(memory_slice(r, sizeof(int16_t) * MLKEM_N))
  ensures(array_abs_bound(r, 0, MLKEM_N, MLKEM_Q))
);

#define mlk_poly_mulcache_compute_rv32im_fastmul_asm \
  MLK_NAMESPACE(poly_mulcache_compute_rv32im_fastmul_asm)
void mlk_poly_mulcache_compute_rv32im_fastmul_asm(int16_t cache[MLKEM_N / 2],
                                                  const int16_t a[MLKEM_N],
                                                  const int32_t zetas[64])
/* This must be kept in sync with the HOL-Light subroutine specification in
 * proofs/hol_light/riscv32/proofs/mlkem_poly_mulcache_compute_rv32im_asm.ml. */
__contract__(
  requires(memory_no_alias(cache, sizeof(int16_t) * (MLKEM_N / 2)))
  requires(memory_no_alias(a, sizeof(int16_t) * MLKEM_N))
  requires(zetas == mlk_rv32im_mulcache_zetas)
  assigns(memory_slice(cache, sizeof(int16_t) * (MLKEM_N / 2)))
  ensures(array_abs_bound(cache, 0, MLKEM_N / 2, MLKEM_Q))
);

#define mlk_polyvec_basemul_acc_montgomery_cached_k2_rv32im_fastmul_asm \
  MLK_NAMESPACE(polyvec_basemul_acc_montgomery_cached_k2_rv32im_fastmul_asm)
void mlk_polyvec_basemul_acc_montgomery_cached_k2_rv32im_fastmul_asm(
    int16_t r[MLKEM_N], const int16_t a[2 * MLKEM_N],
    const int16_t b[2 * MLKEM_N], const int16_t b_cache[2 * (MLKEM_N / 2)])
/* This must be kept in sync with the HOL-Light subroutine specification in
 * proofs/hol_light/riscv32/proofs/
 * mlkem_polyvec_basemul_acc_montgomery_cached_k2_rv32im_asm.ml. */
__contract__(
  requires(memory_no_alias(r, sizeof(int16_t) * MLKEM_N))
  requires(memory_no_alias(a, sizeof(int16_t) * 2 * MLKEM_N))
  requires(memory_no_alias(b, sizeof(int16_t) * 2 * MLKEM_N))
  requires(memory_no_alias(b_cache, sizeof(int16_t) * 2 * (MLKEM_N / 2)))
  requires(array_bound(a, 0, 2 * MLKEM_N, 0, MLKEM_UINT12_LIMIT))
  assigns(memory_slice(r, sizeof(int16_t) * MLKEM_N))
);

#define mlk_polyvec_basemul_acc_montgomery_cached_k3_rv32im_fastmul_asm \
  MLK_NAMESPACE(polyvec_basemul_acc_montgomery_cached_k3_rv32im_fastmul_asm)
void mlk_polyvec_basemul_acc_montgomery_cached_k3_rv32im_fastmul_asm(
    int16_t r[MLKEM_N], const int16_t a[3 * MLKEM_N],
    const int16_t b[3 * MLKEM_N], const int16_t b_cache[3 * (MLKEM_N / 2)])
/* This must be kept in sync with the HOL-Light subroutine specification in
 * proofs/hol_light/riscv32/proofs/
 * mlkem_polyvec_basemul_acc_montgomery_cached_k3_rv32im_asm.ml. */
__contract__(
  requires(memory_no_alias(r, sizeof(int16_t) * MLKEM_N))
  requires(memory_no_alias(a, sizeof(int16_t) * 3 * MLKEM_N))
  requires(memory_no_alias(b, sizeof(int16_t) * 3 * MLKEM_N))
  requires(memory_no_alias(b_cache, sizeof(int16_t) * 3 * (MLKEM_N / 2)))
  requires(array_bound(a, 0, 3 * MLKEM_N, 0, MLKEM_UINT12_LIMIT))
  assigns(memory_slice(r, sizeof(int16_t) * MLKEM_N))
);

#define mlk_polyvec_basemul_acc_montgomery_cached_k4_rv32im_fastmul_asm \
  MLK_NAMESPACE(polyvec_basemul_acc_montgomery_cached_k4_rv32im_fastmul_asm)
void mlk_polyvec_basemul_acc_montgomery_cached_k4_rv32im_fastmul_asm(
    int16_t r[MLKEM_N], const int16_t a[4 * MLKEM_N],
    const int16_t b[4 * MLKEM_N], const int16_t b_cache[4 * (MLKEM_N / 2)])
/* This must be kept in sync with the HOL-Light subroutine specification in
 * proofs/hol_light/riscv32/proofs/
 * mlkem_polyvec_basemul_acc_montgomery_cached_k4_rv32im_asm.ml. */
__contract__(
  requires(memory_no_alias(r, sizeof(int16_t) * MLKEM_N))
  requires(memory_no_alias(a, sizeof(int16_t) * 4 * MLKEM_N))
  requires(memory_no_alias(b, sizeof(int16_t) * 4 * MLKEM_N))
  requires(memory_no_alias(b_cache, sizeof(int16_t) * 4 * (MLKEM_N / 2)))
  requires(array_bound(a, 0, 4 * MLKEM_N, 0, MLKEM_UINT12_LIMIT))
  assigns(memory_slice(r, sizeof(int16_t) * MLKEM_N))
);

#define mlk_rej_uniform_rv32im_asm MLK_NAMESPACE(rej_uniform_rv32im_asm)
MLK_MUST_CHECK_RETURN_VALUE
unsigned mlk_rej_uniform_rv32im_asm(int16_t r[MLKEM_N], const uint8_t *buf,
                                    unsigned buflen)
/* This must be kept in sync with the HOL-Light specification in
 * proofs/hol_light/riscv32/proofs/mlkem_rej_uniform_rv32im_asm.ml. */
__contract__(
  requires(buflen > 0 && buflen % 12 == 0)
  requires(memory_no_alias(buf, buflen))
  requires(memory_no_alias(r, sizeof(int16_t) * MLKEM_N))
  assigns(memory_slice(r, sizeof(int16_t) * MLKEM_N))
  ensures(return_value <= MLKEM_N)
  ensures(array_bound(r, 0, return_value, 0, MLKEM_Q))
);

#endif /* !MLK_NATIVE_RV32IM_SRC_ARITH_NATIVE_RV32IM_H */
