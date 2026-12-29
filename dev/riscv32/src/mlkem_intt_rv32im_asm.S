/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/*
 * RV32-IM ML-KEM inverse NTT, fast-multiplier variant.
 *
 * Thin wrapper: the kernel body is shared via mlkem_intt_rv32im_asm.i, which
 * computes the Plantard multiplication by q with a single `mulh` here.
 * `native/rv32im/fastmul.h` selects this wrapper.
 */

/*yaml
  Name: intt_rv32im_fastmul_asm
  Description: RV32IM ML-KEM inverse NTT optimized for fast multipliers
  Signature: void mlk_intt_rv32im_fastmul_asm(int16_t r[256], const int32_t zetas[127])
  ABI:
    Architecture: riscv32
    CallingConvention: ILP32
    Features: [RV32M]
    a0:
      type: buffer
      size_bytes: 512
      permissions: read/write
      c_parameter: int16_t r[256]
      description: Input/output polynomial (256 x int16_t)
    a1:
      type: buffer
      size_bytes: 508
      permissions: read-only
      c_parameter: const int32_t zetas[127]
      description: Twiddle table (127 Plantard constants)
*/

#include "../../../common.h"
#if defined(MLK_SYS_RISCV32_M) && \
    defined(MLK_ARITH_BACKEND_RV32IM) && \
    !defined(MLK_CONFIG_MULTILEVEL_NO_SHARED) && \
    defined(MLK_RV32IM_NEED_FASTMUL) && \
    (!defined(MLK_CONFIG_NO_ENCAPS_API) || \
     !defined(MLK_CONFIG_NO_DECAPS_API))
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
        .global MLK_ASM_NAMESPACE(intt_rv32im_fastmul_asm)
        .balign 4
MLK_ASM_FN_SYMBOL(intt_rv32im_fastmul_asm)

#include "mlkem_intt_rv32im_asm.i"

/* simpasm: footer-start */
        .option pop
#endif /* MLK_SYS_RISCV32_M && MLK_ARITH_BACKEND_RV32IM && \
          !MLK_CONFIG_MULTILEVEL_NO_SHARED && MLK_RV32IM_NEED_FASTMUL && \
          (!MLK_CONFIG_NO_ENCAPS_API || !MLK_CONFIG_NO_DECAPS_API) */
