/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/*
 * RV32-IM ML-KEM multiplication cache, fast-multiplier variant.
 *
 * Thin wrapper: the kernel body is shared via mlkem_poly_mulcache_compute_rv32im_asm.i, which
 * computes the Plantard multiplication by q with a single `mulh` here.
 * `native/rv32im/fastmul.h` selects this wrapper.
 */

/*yaml
  Name: poly_mulcache_compute_rv32im_fastmul_asm
  Description: RV32IM ML-KEM multiplication cache computation optimized for fast multipliers
  Signature: void mlk_poly_mulcache_compute_rv32im_fastmul_asm(int16_t cache[128], const int16_t a[256], const int32_t zetas[64])
  ABI:
    Architecture: riscv32
    CallingConvention: ILP32
    Features: [RV32M]
    a0:
      type: buffer
      size_bytes: 256
      permissions: write-only
      c_parameter: int16_t cache[128]
      description: Output multiplication cache (128 x int16_t)
    a1:
      type: buffer
      size_bytes: 512
      permissions: read-only
      c_parameter: const int16_t a[256]
      description: Input polynomial (256 x int16_t)
    a2:
      type: buffer
      size_bytes: 256
      permissions: read-only
      c_parameter: const int32_t zetas[64]
      description: Twiddle table (64 Plantard constants)
*/

#include "../../../common.h"
#if defined(MLK_SYS_RISCV32_M) && \
    defined(MLK_ARITH_BACKEND_RV32IM) && \
    !defined(MLK_CONFIG_MULTILEVEL_NO_SHARED) && \
    defined(MLK_RV32IM_NEED_FASTMUL)
        /* Without linker relaxation, GNU as resolves the branches to .L
         * labels and leaves no relocations in the kernel. It uses the
         * setting in force at the end of the file, so keep this outside
         * the push/pop below. */
        .option norelax
        /* Keep RV32IMC builds byte-identical to the verified RV32IM code. */
        .option push
        .option norvc
/* simpasm: header-end */

        .text
        .global MLK_ASM_NAMESPACE(poly_mulcache_compute_rv32im_fastmul_asm)
        .balign 4
MLK_ASM_FN_SYMBOL(poly_mulcache_compute_rv32im_fastmul_asm)

#include "mlkem_poly_mulcache_compute_rv32im_asm.i"

/* simpasm: footer-start */
        .option pop
#endif /* MLK_SYS_RISCV32_M && MLK_ARITH_BACKEND_RV32IM && \
          !MLK_CONFIG_MULTILEVEL_NO_SHARED && MLK_RV32IM_NEED_FASTMUL */
