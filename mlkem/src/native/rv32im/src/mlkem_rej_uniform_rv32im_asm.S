/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/*
 * RV32-IM uniform rejection sampling. Parses buf as consecutive 3-byte
 * groups, each holding two little-endian 12-bit candidates, and stores the
 * candidates t < q to r until 256 coefficients have been written or the
 * input is exhausted. Returns the number of coefficients written.
 *
 * buflen must be a positive multiple of 12 and buf must be 4-byte aligned.
 * Both loops read 12 bytes (eight candidates) with three word loads. Each
 * candidate is stored unconditionally and the output pointer advances by 2
 * only if it is accepted. The main loop processes at most 31 groups, which
 * store at most 496 bytes and so stay within r[0, 256). The tail loop
 * checks the output pointer after every store instead. The loop exits
 * test pointers only for equality, so they hold even if r or buf ends at
 * the top of the address space.
 *
 * The frontend calls the native function only on the MLK_ALIGN buffers of
 * mlk_poly_rej_uniform and mlk_poly_rej_uniform_x4.
 *
 * The input is public (the expansion of rho), so the control flow may
 * depend on it.
 */

/*yaml
  Name: rej_uniform_rv32im_asm
  Description: RV32IM uniform rejection sampling mod q
  Signature: unsigned mlk_rej_uniform_rv32im_asm(int16_t r[256], const uint8_t *buf, unsigned buflen)
  ABI:
    Architecture: riscv32
    CallingConvention: ILP32
    Features: [RV32M]
    a0:
      type: buffer
      size_bytes: 512
      permissions: write-only
      c_parameter: int16_t r[256]
      description: Output coefficients
    a1:
      type: buffer
      size_bytes: a2
      permissions: read-only
      c_parameter: const uint8_t *buf
      description: Uniform random bytes, 4-byte aligned
    a2:
      type: scalar
      c_parameter: unsigned buflen
      description: Length of buf, a positive multiple of 12
      test_with: 504  # MLKEM_GEN_MATRIX_NBLOCKS * MLK_XOF_RATE
*/

#include "../../../common.h"
#if defined(MLK_SYS_RISCV32_M) && defined(MLK_ARITH_BACKEND_RV32IM) && \
    !defined(MLK_CONFIG_MULTILEVEL_NO_SHARED)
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
 *   dev/riscv32/src/mlkem_rej_uniform_rv32im_asm.S using scripts/simpasm. Do not modify it directly.
 */

.text
.balign 4
.global MLK_ASM_NAMESPACE(rej_uniform_rv32im_asm)
MLK_ASM_FN_SYMBOL(rej_uniform_rv32im_asm)

        .cfi_startproc
        lui t0, 0x1
        addi t0, t0, -0x2ff
        lui t1, 0x1
        addi t1, t1, -0x1
        mv a3, a0
        addi a5, a0, 0x200
        add a6, a1, a2
        li t3, 0x174
        mv t4, a2
        bgeu t3, a2, .Lmlk_rej_uniform_rv32im_main_len
        mv t4, t3

.Lmlk_rej_uniform_rv32im_main_len:
        add a4, a1, t4

.Lmlk_rej_uniform_rv32im_loop:
        lw t3, 0x0(a1)
        lw t4, 0x4(a1)
        lw t5, 0x8(a1)
        addi a1, a1, 0xc
        and t6, t3, t1
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        srli t6, t3, 0xc
        and t6, t6, t1
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        srli t6, t3, 0x18
        slli a7, t4, 0x8
        add t6, t6, a7
        and t6, t6, t1
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        srli t6, t4, 0x4
        and t6, t6, t1
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        srli t6, t4, 0x10
        and t6, t6, t1
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        srli t6, t4, 0x1c
        slli a7, t5, 0x4
        add t6, t6, a7
        and t6, t6, t1
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        srli t6, t5, 0x8
        and t6, t6, t1
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        srli t6, t5, 0x14
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        bne a1, a4, .Lmlk_rej_uniform_rv32im_loop
        beq a1, a6, .Lmlk_rej_uniform_rv32im_done

.Lmlk_rej_uniform_rv32im_tail:
        lw t3, 0x0(a1)
        lw t4, 0x4(a1)
        lw t5, 0x8(a1)
        addi a1, a1, 0xc
        and t6, t3, t1
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        beq a3, a5, .Lmlk_rej_uniform_rv32im_done
        srli t6, t3, 0xc
        and t6, t6, t1
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        beq a3, a5, .Lmlk_rej_uniform_rv32im_done
        srli t6, t3, 0x18
        slli a7, t4, 0x8
        add t6, t6, a7
        and t6, t6, t1
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        beq a3, a5, .Lmlk_rej_uniform_rv32im_done
        srli t6, t4, 0x4
        and t6, t6, t1
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        beq a3, a5, .Lmlk_rej_uniform_rv32im_done
        srli t6, t4, 0x10
        and t6, t6, t1
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        beq a3, a5, .Lmlk_rej_uniform_rv32im_done
        srli t6, t4, 0x1c
        slli a7, t5, 0x4
        add t6, t6, a7
        and t6, t6, t1
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        beq a3, a5, .Lmlk_rej_uniform_rv32im_done
        srli t6, t5, 0x8
        and t6, t6, t1
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        beq a3, a5, .Lmlk_rej_uniform_rv32im_done
        srli t6, t5, 0x14
        sltu a7, t6, t0
        sh t6, 0x0(a3)
        slli a7, a7, 0x1
        add a3, a3, a7
        beq a3, a5, .Lmlk_rej_uniform_rv32im_done
        bne a1, a6, .Lmlk_rej_uniform_rv32im_tail

.Lmlk_rej_uniform_rv32im_done:
        sub a0, a3, a0
        srli a0, a0, 0x1
        ret
        .cfi_endproc

MLK_ASM_FN_SIZE(rej_uniform_rv32im_asm)

        .option pop
#endif /* MLK_SYS_RISCV32_M && MLK_ARITH_BACKEND_RV32IM && \
          !MLK_CONFIG_MULTILEVEL_NO_SHARED */

#if defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
