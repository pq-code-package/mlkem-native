/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/*
 * RV32-IM ML-KEM base multiplication of length-4 polynomial vectors, fast-multiplier variant.
 *
 * Thin wrapper: the kernel body is shared via mlkem_polyvec_basemul_acc_montgomery_cached_rv32im_asm.i, which
 * computes the Barrett low(t*q) reduction with a single multiply by q here.
 * `native/rv32im/fastmul.h` selects this wrapper.
 */

/*yaml
  Name: polyvec_basemul_acc_montgomery_cached_k4_rv32im_fastmul_asm
  Description: RV32IM ML-KEM base multiplication with accumulation of length-4 polynomial vectors optimized for fast multipliers
  Signature: void mlk_polyvec_basemul_acc_montgomery_cached_k4_rv32im_fastmul_asm(int16_t r[256], const int16_t a[1024], const int16_t b[1024], const int16_t b_cache[512])
  ABI:
    Architecture: riscv32
    CallingConvention: ILP32
    Features: [RV32M]
    a0:
      type: buffer
      size_bytes: 512
      permissions: write-only
      c_parameter: int16_t r[256]
      description: Output polynomial (256 x int16_t)
    a1:
      type: buffer
      size_bytes: 2048
      permissions: read-only
      c_parameter: const int16_t a[1024]
      description: First polynomial vector (4 x 256 x int16_t)
    a2:
      type: buffer
      size_bytes: 2048
      permissions: read-only
      c_parameter: const int16_t b[1024]
      description: Second polynomial vector (4 x 256 x int16_t)
    a3:
      type: buffer
      size_bytes: 1024
      permissions: read-only
      c_parameter: const int16_t b_cache[512]
      description: Multiplication cache of b (4 x 128 x int16_t)
*/

#include "../../../common.h"
#if defined(MLK_SYS_RISCV32_M) && \
    defined(MLK_ARITH_BACKEND_RV32IM) && \
    !defined(MLK_CONFIG_MULTILEVEL_NO_SHARED) && \
    defined(MLK_RV32IM_NEED_FASTMUL) && \
    (defined(MLK_CONFIG_MULTILEVEL_WITH_SHARED) || MLKEM_K == 4)
        /* Without linker relaxation, GNU as resolves the branches to .L
         * labels and leaves no relocations in the kernel. It uses the
         * setting in force at the end of the file, so keep this outside
         * the push/pop below. */
        .option norelax
        /* Keep RV32IMC builds byte-identical to the verified RV32IM code. */
        .option push
        .option norvc

/*
 * WARNING: This file is auto-derived from the mlkem-native source file
 *   dev/riscv32/src/mlkem_polyvec_basemul_acc_montgomery_cached_k4_rv32im_asm.S using scripts/simpasm. Do not modify it directly.
 */

.text
.balign 4
.global MLK_ASM_NAMESPACE(polyvec_basemul_acc_montgomery_cached_k4_rv32im_fastmul_asm)
MLK_ASM_FN_SYMBOL(polyvec_basemul_acc_montgomery_cached_k4_rv32im_fastmul_asm)

        .cfi_startproc
        addi sp, sp, -0x10
        .cfi_adjust_cfa_offset 0x10
        sw s0, 0x0(sp)
        .cfi_rel_offset s0, 0x0
        sw s1, 0x4(sp)
        .cfi_rel_offset s1, 0x4
        lui t0, 0x1
        addi t0, t0, -0x2ff
        li s0, 0xa9
        lui s1, 0xcff0
        addi s1, s1, 0x14
        addi t3, a0, 0x200

.Lmlk_polyvec_basemul_acc_montgomery_cached_rv32im_k4_loop:
        li a4, 0x0
        li a5, 0x0
        lh a6, 0x0(a1)
        lh a7, 0x2(a1)
        lh t1, 0x0(a2)
        lh t2, 0x2(a2)
        lh t4, 0x0(a3)
        mul t5, a6, t1
        add a4, a4, t5
        mul t5, a7, t4
        add a4, a4, t5
        mul t5, a6, t2
        add a5, a5, t5
        mul t5, a7, t1
        add a5, a5, t5
        lh a6, 0x200(a1)
        lh a7, 0x202(a1)
        lh t1, 0x200(a2)
        lh t2, 0x202(a2)
        lh t4, 0x100(a3)
        mul t5, a6, t1
        add a4, a4, t5
        mul t5, a7, t4
        add a4, a4, t5
        mul t5, a6, t2
        add a5, a5, t5
        mul t5, a7, t1
        add a5, a5, t5
        lh a6, 0x400(a1)
        lh a7, 0x402(a1)
        lh t1, 0x400(a2)
        lh t2, 0x402(a2)
        lh t4, 0x200(a3)
        mul t5, a6, t1
        add a4, a4, t5
        mul t5, a7, t4
        add a4, a4, t5
        mul t5, a6, t2
        add a5, a5, t5
        mul t5, a7, t1
        add a5, a5, t5
        lh a6, 0x600(a1)
        lh a7, 0x602(a1)
        lh t1, 0x600(a2)
        lh t2, 0x602(a2)
        lh t4, 0x300(a3)
        mul t5, a6, t1
        add a4, a4, t5
        mul t5, a7, t4
        add a4, a4, t5
        mul t5, a6, t2
        add a5, a5, t5
        mul t5, a7, t1
        add a5, a5, t5
        mulh t5, a4, s1
        mul t6, a4, s0
        mul t5, t5, t0
        sub t6, t6, t5
        sh t6, 0x0(a0)
        mulh t5, a5, s1
        mul t6, a5, s0
        mul t5, t5, t0
        sub t6, t6, t5
        sh t6, 0x2(a0)
        addi a1, a1, 0x4
        addi a2, a2, 0x4
        addi a3, a3, 0x2
        addi a0, a0, 0x4
        bne a0, t3, .Lmlk_polyvec_basemul_acc_montgomery_cached_rv32im_k4_loop
        lw s0, 0x0(sp)
        .cfi_restore s0
        lw s1, 0x4(sp)
        .cfi_restore s1
        addi sp, sp, 0x10
        .cfi_adjust_cfa_offset -0x10
        ret
        .cfi_endproc

MLK_ASM_FN_SIZE(polyvec_basemul_acc_montgomery_cached_k4_rv32im_fastmul_asm)

        .option pop
#endif /* MLK_SYS_RISCV32_M && MLK_ARITH_BACKEND_RV32IM && \
          !MLK_CONFIG_MULTILEVEL_NO_SHARED && MLK_RV32IM_NEED_FASTMUL && \
          (MLK_CONFIG_MULTILEVEL_WITH_SHARED || MLKEM_K == 4) */

#if defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
