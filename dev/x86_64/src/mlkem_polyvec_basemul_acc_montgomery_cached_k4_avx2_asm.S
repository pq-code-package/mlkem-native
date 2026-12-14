/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

#include "../../../common.h"
#if defined(MLK_SYS_X86_64_AVX2) && \
    defined(MLK_ARITH_BACKEND_X86_64_DEFAULT) && \
    !defined(MLK_CONFIG_MULTILEVEL_NO_SHARED) && \
    (defined(MLK_CONFIG_MULTILEVEL_WITH_SHARED) || MLKEM_K == 4)
/*yaml
  Name: polyvec_basemul_acc_montgomery_cached_k4_avx2_asm
  Description: x86_64 AVX2 base multiplication with accumulation (k=4)
  Signature: void mlk_polyvec_basemul_acc_montgomery_cached_k4_avx2_asm(int16_t *r, const int16_t *a, const int16_t *b, const int16_t *b_cache)
  ABI:
    Architecture: x86_64
    CallingConvention: SysV
    Features: [AVX2]
    rdi:
      type: buffer
      size_bytes: 512
      permissions: read/write
      c_parameter: int16_t *r
      description: Output polynomial (256 x int16_t)
    rsi:
      type: buffer
      size_bytes: 2048
      permissions: read-only
      c_parameter: const int16_t *a
      description: Input polyvec a (4 x 256 x int16_t)
    rdx:
      type: buffer
      size_bytes: 2048
      permissions: read-only
      c_parameter: const int16_t *b
      description: Input polyvec b (4 x 256 x int16_t)
    rcx:
      type: buffer
      size_bytes: 1024
      permissions: read-only
      c_parameter: const int16_t *b_cache
      description: Mulcache for b (4 x 128 x int16_t)
*/

/* simpasm: header-end */

#include "consts_avx2.h"
#include "poly_basemul.inc"

.global MLK_ASM_NAMESPACE(polyvec_basemul_acc_montgomery_cached_k4_avx2_asm)
.balign 4
MLK_ASM_FN_SYMBOL(polyvec_basemul_acc_montgomery_cached_k4_avx2_asm)

polyvec_basemul 4

/* Clear upper halves of YMM registers to avoid a performance
 * penalty when switching to SSE. */
vzeroupper
ret

/* simpasm: footer-start */
#endif /* MLK_SYS_X86_64_AVX2 && MLK_ARITH_BACKEND_X86_64_DEFAULT && \
          !MLK_CONFIG_MULTILEVEL_NO_SHARED && \
          (MLK_CONFIG_MULTILEVEL_WITH_SHARED || MLKEM_K == 4) */
