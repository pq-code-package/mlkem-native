/*
 * Copyright (c) The mlkem-native project authors
 * Copyright (c) The mldsa-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

#ifndef MLK_NATIVE_RV32IM_FASTMUL_H
#define MLK_NATIVE_RV32IM_FASTMUL_H

#if !defined(MLK_SYS_RISCV32_M)
#error This backend can only be used on RV32 targets with the M extension.
#endif

/*
 * Arithmetic backend for the RISC-V RV32-IM ISA and the ILP32, ILP32F, and
 * ILP32D family of ABIs. This is the default arithmetic backend selected by
 * mlkem/src/native/meta.h on RV32IM targets.
 *
 * This profile multiplies by q with RV32M multiplications: a `mulh` by q*2^16
 * in the Plantard multiplications and a low `mul` in the Barrett
 * multiplication of the base multiplication.
 *
 * The assembly has fixed control flow and secret-independent memory
 * addresses. Constant-time use also relies on the target's 32-bit multiplier
 * executing RV32M mul and mulh with data-independent latency. RV32IM does not
 * architecturally guarantee this property; integrators must establish it for
 * the selected core. HOL-Light proves functional correctness, memory safety,
 * and secret-independent execution subject to that multiplier assumption.
 * CBMC proves that these C wrappers satisfy the native arithmetic contracts.
 */

/* Set of primitives that this backend replaces. */
#define MLK_USE_NATIVE_NTT
#define MLK_USE_NATIVE_INTT
#define MLK_USE_NATIVE_POLY_REDUCE
#define MLK_USE_NATIVE_POLY_TOMONT
#define MLK_USE_NATIVE_POLY_MULCACHE_COMPUTE
#define MLK_USE_NATIVE_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED
#define MLK_USE_NATIVE_REJ_UNIFORM

/* Identifier for this backend so that source and assembly files
 * in the build can be appropriately guarded. */
#define MLK_ARITH_BACKEND_RV32IM

#define MLK_RV32IM_NEED_FASTMUL

#if !defined(__ASSEMBLER__)
#include "../api.h"
#include "src/arith_native_rv32im.h"

MLK_MUST_CHECK_RETURN_VALUE
static MLK_INLINE int mlk_ntt_native(int16_t data[MLKEM_N])
{
  mlk_ntt_rv32im_fastmul_asm(data, mlk_rv32im_ntt_zetas);
  return MLK_NATIVE_FUNC_SUCCESS;
}

#if !defined(MLK_CONFIG_NO_ENCAPS_API) || !defined(MLK_CONFIG_NO_DECAPS_API)
MLK_MUST_CHECK_RETURN_VALUE
static MLK_INLINE int mlk_intt_native(int16_t data[MLKEM_N])
{
  mlk_intt_rv32im_fastmul_asm(data, mlk_rv32im_intt_zetas);
  return MLK_NATIVE_FUNC_SUCCESS;
}
#endif /* !MLK_CONFIG_NO_ENCAPS_API || !MLK_CONFIG_NO_DECAPS_API */

MLK_MUST_CHECK_RETURN_VALUE
static MLK_INLINE int mlk_poly_reduce_native(int16_t data[MLKEM_N])
{
  mlk_poly_reduce_rv32im_fastmul_asm(data);
  return MLK_NATIVE_FUNC_SUCCESS;
}

#if !defined(MLK_CONFIG_NO_KEYPAIR_API)
MLK_MUST_CHECK_RETURN_VALUE
static MLK_INLINE int mlk_poly_tomont_native(int16_t data[MLKEM_N])
{
  mlk_poly_tomont_rv32im_fastmul_asm(data);
  return MLK_NATIVE_FUNC_SUCCESS;
}
#endif /* !MLK_CONFIG_NO_KEYPAIR_API */

MLK_MUST_CHECK_RETURN_VALUE
static MLK_INLINE int mlk_poly_mulcache_compute_native(int16_t x[MLKEM_N / 2],
                                                       const int16_t y[MLKEM_N])
{
  mlk_poly_mulcache_compute_rv32im_fastmul_asm(x, y, mlk_rv32im_mulcache_zetas);
  return MLK_NATIVE_FUNC_SUCCESS;
}

#if defined(MLK_CONFIG_MULTILEVEL_WITH_SHARED) || MLKEM_K == 2
MLK_MUST_CHECK_RETURN_VALUE
static MLK_INLINE int mlk_polyvec_basemul_acc_montgomery_cached_k2_native(
    int16_t r[MLKEM_N], const int16_t a[2 * MLKEM_N],
    const int16_t b[2 * MLKEM_N], const int16_t b_cache[2 * (MLKEM_N / 2)])
{
  mlk_polyvec_basemul_acc_montgomery_cached_k2_rv32im_fastmul_asm(r, a, b,
                                                                  b_cache);
  return MLK_NATIVE_FUNC_SUCCESS;
}
#endif /* MLK_CONFIG_MULTILEVEL_WITH_SHARED || MLKEM_K == 2 */

#if defined(MLK_CONFIG_MULTILEVEL_WITH_SHARED) || MLKEM_K == 3
MLK_MUST_CHECK_RETURN_VALUE
static MLK_INLINE int mlk_polyvec_basemul_acc_montgomery_cached_k3_native(
    int16_t r[MLKEM_N], const int16_t a[3 * MLKEM_N],
    const int16_t b[3 * MLKEM_N], const int16_t b_cache[3 * (MLKEM_N / 2)])
{
  mlk_polyvec_basemul_acc_montgomery_cached_k3_rv32im_fastmul_asm(r, a, b,
                                                                  b_cache);
  return MLK_NATIVE_FUNC_SUCCESS;
}
#endif /* MLK_CONFIG_MULTILEVEL_WITH_SHARED || MLKEM_K == 3 */

#if defined(MLK_CONFIG_MULTILEVEL_WITH_SHARED) || MLKEM_K == 4
MLK_MUST_CHECK_RETURN_VALUE
static MLK_INLINE int mlk_polyvec_basemul_acc_montgomery_cached_k4_native(
    int16_t r[MLKEM_N], const int16_t a[4 * MLKEM_N],
    const int16_t b[4 * MLKEM_N], const int16_t b_cache[4 * (MLKEM_N / 2)])
{
  mlk_polyvec_basemul_acc_montgomery_cached_k4_rv32im_fastmul_asm(r, a, b,
                                                                  b_cache);
  return MLK_NATIVE_FUNC_SUCCESS;
}
#endif /* MLK_CONFIG_MULTILEVEL_WITH_SHARED || MLKEM_K == 4 */

MLK_MUST_CHECK_RETURN_VALUE
static MLK_INLINE int mlk_rej_uniform_native(int16_t *r, unsigned len,
                                             const uint8_t *buf,
                                             unsigned buflen)
{
  if (len != MLKEM_N || buflen == 0 || buflen % 12 != 0 ||
      (uintptr_t)buf % 4 != 0)
  {
    return MLK_NATIVE_FUNC_FALLBACK;
  }

  /* Safety: outlen is at most MLKEM_N, hence, this cast is safe. */
  return (int)mlk_rej_uniform_rv32im_asm(r, buf, buflen);
}

#endif /* !__ASSEMBLER__ */

#endif /* !MLK_NATIVE_RV32IM_FASTMUL_H */
