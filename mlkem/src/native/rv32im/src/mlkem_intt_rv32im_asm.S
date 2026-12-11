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

/*
 * WARNING: This file is auto-derived from the mlkem-native source file
 *   dev/riscv32/src/mlkem_intt_rv32im_asm.S using scripts/simpasm. Do not modify it directly.
 */

.text
.balign 4
.global MLK_ASM_NAMESPACE(intt_rv32im_fastmul_asm)
MLK_ASM_FN_SYMBOL(intt_rv32im_fastmul_asm)

        .cfi_startproc
        addi sp, sp, -0x30
        .cfi_adjust_cfa_offset 0x30
        sw s0, 0x0(sp)
        .cfi_rel_offset s0, 0x0
        sw s1, 0x4(sp)
        .cfi_rel_offset s1, 0x4
        sw s2, 0x8(sp)
        .cfi_rel_offset s2, 0x8
        sw s3, 0xc(sp)
        .cfi_rel_offset s3, 0xc
        sw s4, 0x10(sp)
        .cfi_rel_offset s4, 0x10
        sw s5, 0x14(sp)
        .cfi_rel_offset s5, 0x14
        sw s6, 0x18(sp)
        .cfi_rel_offset s6, 0x18
        sw s7, 0x1c(sp)
        .cfi_rel_offset s7, 0x1c
        sw s8, 0x20(sp)
        .cfi_rel_offset s8, 0x20
        sw s9, 0x24(sp)
        .cfi_rel_offset s9, 0x24
        sw s10, 0x28(sp)
        .cfi_rel_offset s10, 0x28
        sw s11, 0x2c(sp)
        .cfi_rel_offset s11, 0x2c
        lui t0, 0xd010
        lui t2, 0x13b
        addi t2, t2, -0x49
        mv t4, a0
        addi t3, a0, 0x200

.Lmlk_intt_rv32im_p1_loop:
        lh s0, 0x0(t4)
        lh s1, 0x4(t4)
        lh s2, 0x8(t4)
        lh s3, 0xc(t4)
        lh s4, 0x10(t4)
        lh s5, 0x14(t4)
        lh s6, 0x18(t4)
        lh s7, 0x1c(t4)
        lh s8, 0x20(t4)
        lh s9, 0x24(t4)
        lh s10, 0x28(t4)
        lh s11, 0x2c(t4)
        lh a4, 0x30(t4)
        lh a5, 0x34(t4)
        lh a6, 0x38(t4)
        lh a7, 0x3c(t4)
        lw a2, 0x0(a1)
        sub a3, s1, s0
        add s0, s0, s1
        mul s1, a3, a2
        srai s1, s1, 0x10
        addi s1, s1, 0x8
        mulh s1, s1, t0
        lw a2, 0x4(a1)
        sub a3, s3, s2
        add s2, s2, s3
        mul s3, a3, a2
        srai s3, s3, 0x10
        addi s3, s3, 0x8
        mulh s3, s3, t0
        lw a2, 0x8(a1)
        sub a3, s5, s4
        add s4, s4, s5
        mul s5, a3, a2
        srai s5, s5, 0x10
        addi s5, s5, 0x8
        mulh s5, s5, t0
        lw a2, 0xc(a1)
        sub a3, s7, s6
        add s6, s6, s7
        mul s7, a3, a2
        srai s7, s7, 0x10
        addi s7, s7, 0x8
        mulh s7, s7, t0
        lw a2, 0x10(a1)
        sub a3, s9, s8
        add s8, s8, s9
        mul s9, a3, a2
        srai s9, s9, 0x10
        addi s9, s9, 0x8
        mulh s9, s9, t0
        lw a2, 0x14(a1)
        sub a3, s11, s10
        add s10, s10, s11
        mul s11, a3, a2
        srai s11, s11, 0x10
        addi s11, s11, 0x8
        mulh s11, s11, t0
        lw a2, 0x18(a1)
        sub a3, a5, a4
        add a4, a4, a5
        mul a5, a3, a2
        srai a5, a5, 0x10
        addi a5, a5, 0x8
        mulh a5, a5, t0
        lw a2, 0x1c(a1)
        sub a3, a7, a6
        add a6, a6, a7
        mul a7, a3, a2
        srai a7, a7, 0x10
        addi a7, a7, 0x8
        mulh a7, a7, t0
        lw a2, 0x20(a1)
        sub a3, s2, s0
        add s0, s0, s2
        mul s2, a3, a2
        srai s2, s2, 0x10
        addi s2, s2, 0x8
        mulh s2, s2, t0
        sub a3, s3, s1
        add s1, s1, s3
        mul s3, a3, a2
        srai s3, s3, 0x10
        addi s3, s3, 0x8
        mulh s3, s3, t0
        lw a2, 0x24(a1)
        sub a3, s6, s4
        add s4, s4, s6
        mul s6, a3, a2
        srai s6, s6, 0x10
        addi s6, s6, 0x8
        mulh s6, s6, t0
        sub a3, s7, s5
        add s5, s5, s7
        mul s7, a3, a2
        srai s7, s7, 0x10
        addi s7, s7, 0x8
        mulh s7, s7, t0
        lw a2, 0x28(a1)
        sub a3, s10, s8
        add s8, s8, s10
        mul s10, a3, a2
        srai s10, s10, 0x10
        addi s10, s10, 0x8
        mulh s10, s10, t0
        sub a3, s11, s9
        add s9, s9, s11
        mul s11, a3, a2
        srai s11, s11, 0x10
        addi s11, s11, 0x8
        mulh s11, s11, t0
        lw a2, 0x2c(a1)
        sub a3, a6, a4
        add a4, a4, a6
        mul a6, a3, a2
        srai a6, a6, 0x10
        addi a6, a6, 0x8
        mulh a6, a6, t0
        sub a3, a7, a5
        add a5, a5, a7
        mul a7, a3, a2
        srai a7, a7, 0x10
        addi a7, a7, 0x8
        mulh a7, a7, t0
        lw a2, 0x30(a1)
        sub a3, s4, s0
        add s0, s0, s4
        mul s4, a3, a2
        srai s4, s4, 0x10
        addi s4, s4, 0x8
        mulh s4, s4, t0
        sub a3, s5, s1
        add s1, s1, s5
        mul s5, a3, a2
        srai s5, s5, 0x10
        addi s5, s5, 0x8
        mulh s5, s5, t0
        sub a3, s6, s2
        add s2, s2, s6
        mul s6, a3, a2
        srai s6, s6, 0x10
        addi s6, s6, 0x8
        mulh s6, s6, t0
        sub a3, s7, s3
        add s3, s3, s7
        mul s7, a3, a2
        srai s7, s7, 0x10
        addi s7, s7, 0x8
        mulh s7, s7, t0
        lw a2, 0x34(a1)
        sub a3, a4, s8
        add s8, s8, a4
        mul a4, a3, a2
        srai a4, a4, 0x10
        addi a4, a4, 0x8
        mulh a4, a4, t0
        sub a3, a5, s9
        add s9, s9, a5
        mul a5, a3, a2
        srai a5, a5, 0x10
        addi a5, a5, 0x8
        mulh a5, a5, t0
        sub a3, a6, s10
        add s10, s10, a6
        mul a6, a3, a2
        srai a6, a6, 0x10
        addi a6, a6, 0x8
        mulh a6, a6, t0
        sub a3, a7, s11
        add s11, s11, a7
        mul a7, a3, a2
        srai a7, a7, 0x10
        addi a7, a7, 0x8
        mulh a7, a7, t0
        lw a2, 0x38(a1)
        sub a3, s8, s0
        add s0, s0, s8
        mul s8, a3, a2
        srai s8, s8, 0x10
        addi s8, s8, 0x8
        mulh s8, s8, t0
        sub a3, s9, s1
        add s1, s1, s9
        mul s9, a3, a2
        srai s9, s9, 0x10
        addi s9, s9, 0x8
        mulh s9, s9, t0
        sub a3, s10, s2
        add s2, s2, s10
        mul s10, a3, a2
        srai s10, s10, 0x10
        addi s10, s10, 0x8
        mulh s10, s10, t0
        sub a3, s11, s3
        add s3, s3, s11
        mul s11, a3, a2
        srai s11, s11, 0x10
        addi s11, s11, 0x8
        mulh s11, s11, t0
        sub a3, a4, s4
        add s4, s4, a4
        mul a4, a3, a2
        srai a4, a4, 0x10
        addi a4, a4, 0x8
        mulh a4, a4, t0
        sub a3, a5, s5
        add s5, s5, a5
        mul a5, a3, a2
        srai a5, a5, 0x10
        addi a5, a5, 0x8
        mulh a5, a5, t0
        sub a3, a6, s6
        add s6, s6, a6
        mul a6, a3, a2
        srai a6, a6, 0x10
        addi a6, a6, 0x8
        mulh a6, a6, t0
        sub a3, a7, s7
        add s7, s7, a7
        mul a7, a3, a2
        srai a7, a7, 0x10
        addi a7, a7, 0x8
        mulh a7, a7, t0
        mul s0, s0, t2
        srai s0, s0, 0x10
        addi s0, s0, 0x8
        mulh s0, s0, t0
        sh s0, 0x0(t4)
        sh s1, 0x4(t4)
        sh s2, 0x8(t4)
        sh s3, 0xc(t4)
        sh s4, 0x10(t4)
        sh s5, 0x14(t4)
        sh s6, 0x18(t4)
        sh s7, 0x1c(t4)
        sh s8, 0x20(t4)
        sh s9, 0x24(t4)
        sh s10, 0x28(t4)
        sh s11, 0x2c(t4)
        sh a4, 0x30(t4)
        sh a5, 0x34(t4)
        sh a6, 0x38(t4)
        sh a7, 0x3c(t4)
        lh s0, 0x2(t4)
        lh s1, 0x6(t4)
        lh s2, 0xa(t4)
        lh s3, 0xe(t4)
        lh s4, 0x12(t4)
        lh s5, 0x16(t4)
        lh s6, 0x1a(t4)
        lh s7, 0x1e(t4)
        lh s8, 0x22(t4)
        lh s9, 0x26(t4)
        lh s10, 0x2a(t4)
        lh s11, 0x2e(t4)
        lh a4, 0x32(t4)
        lh a5, 0x36(t4)
        lh a6, 0x3a(t4)
        lh a7, 0x3e(t4)
        lw a2, 0x0(a1)
        sub a3, s1, s0
        add s0, s0, s1
        mul s1, a3, a2
        srai s1, s1, 0x10
        addi s1, s1, 0x8
        mulh s1, s1, t0
        lw a2, 0x4(a1)
        sub a3, s3, s2
        add s2, s2, s3
        mul s3, a3, a2
        srai s3, s3, 0x10
        addi s3, s3, 0x8
        mulh s3, s3, t0
        lw a2, 0x8(a1)
        sub a3, s5, s4
        add s4, s4, s5
        mul s5, a3, a2
        srai s5, s5, 0x10
        addi s5, s5, 0x8
        mulh s5, s5, t0
        lw a2, 0xc(a1)
        sub a3, s7, s6
        add s6, s6, s7
        mul s7, a3, a2
        srai s7, s7, 0x10
        addi s7, s7, 0x8
        mulh s7, s7, t0
        lw a2, 0x10(a1)
        sub a3, s9, s8
        add s8, s8, s9
        mul s9, a3, a2
        srai s9, s9, 0x10
        addi s9, s9, 0x8
        mulh s9, s9, t0
        lw a2, 0x14(a1)
        sub a3, s11, s10
        add s10, s10, s11
        mul s11, a3, a2
        srai s11, s11, 0x10
        addi s11, s11, 0x8
        mulh s11, s11, t0
        lw a2, 0x18(a1)
        sub a3, a5, a4
        add a4, a4, a5
        mul a5, a3, a2
        srai a5, a5, 0x10
        addi a5, a5, 0x8
        mulh a5, a5, t0
        lw a2, 0x1c(a1)
        sub a3, a7, a6
        add a6, a6, a7
        mul a7, a3, a2
        srai a7, a7, 0x10
        addi a7, a7, 0x8
        mulh a7, a7, t0
        lw a2, 0x20(a1)
        sub a3, s2, s0
        add s0, s0, s2
        mul s2, a3, a2
        srai s2, s2, 0x10
        addi s2, s2, 0x8
        mulh s2, s2, t0
        sub a3, s3, s1
        add s1, s1, s3
        mul s3, a3, a2
        srai s3, s3, 0x10
        addi s3, s3, 0x8
        mulh s3, s3, t0
        lw a2, 0x24(a1)
        sub a3, s6, s4
        add s4, s4, s6
        mul s6, a3, a2
        srai s6, s6, 0x10
        addi s6, s6, 0x8
        mulh s6, s6, t0
        sub a3, s7, s5
        add s5, s5, s7
        mul s7, a3, a2
        srai s7, s7, 0x10
        addi s7, s7, 0x8
        mulh s7, s7, t0
        lw a2, 0x28(a1)
        sub a3, s10, s8
        add s8, s8, s10
        mul s10, a3, a2
        srai s10, s10, 0x10
        addi s10, s10, 0x8
        mulh s10, s10, t0
        sub a3, s11, s9
        add s9, s9, s11
        mul s11, a3, a2
        srai s11, s11, 0x10
        addi s11, s11, 0x8
        mulh s11, s11, t0
        lw a2, 0x2c(a1)
        sub a3, a6, a4
        add a4, a4, a6
        mul a6, a3, a2
        srai a6, a6, 0x10
        addi a6, a6, 0x8
        mulh a6, a6, t0
        sub a3, a7, a5
        add a5, a5, a7
        mul a7, a3, a2
        srai a7, a7, 0x10
        addi a7, a7, 0x8
        mulh a7, a7, t0
        lw a2, 0x30(a1)
        sub a3, s4, s0
        add s0, s0, s4
        mul s4, a3, a2
        srai s4, s4, 0x10
        addi s4, s4, 0x8
        mulh s4, s4, t0
        sub a3, s5, s1
        add s1, s1, s5
        mul s5, a3, a2
        srai s5, s5, 0x10
        addi s5, s5, 0x8
        mulh s5, s5, t0
        sub a3, s6, s2
        add s2, s2, s6
        mul s6, a3, a2
        srai s6, s6, 0x10
        addi s6, s6, 0x8
        mulh s6, s6, t0
        sub a3, s7, s3
        add s3, s3, s7
        mul s7, a3, a2
        srai s7, s7, 0x10
        addi s7, s7, 0x8
        mulh s7, s7, t0
        lw a2, 0x34(a1)
        sub a3, a4, s8
        add s8, s8, a4
        mul a4, a3, a2
        srai a4, a4, 0x10
        addi a4, a4, 0x8
        mulh a4, a4, t0
        sub a3, a5, s9
        add s9, s9, a5
        mul a5, a3, a2
        srai a5, a5, 0x10
        addi a5, a5, 0x8
        mulh a5, a5, t0
        sub a3, a6, s10
        add s10, s10, a6
        mul a6, a3, a2
        srai a6, a6, 0x10
        addi a6, a6, 0x8
        mulh a6, a6, t0
        sub a3, a7, s11
        add s11, s11, a7
        mul a7, a3, a2
        srai a7, a7, 0x10
        addi a7, a7, 0x8
        mulh a7, a7, t0
        lw a2, 0x38(a1)
        sub a3, s8, s0
        add s0, s0, s8
        mul s8, a3, a2
        srai s8, s8, 0x10
        addi s8, s8, 0x8
        mulh s8, s8, t0
        sub a3, s9, s1
        add s1, s1, s9
        mul s9, a3, a2
        srai s9, s9, 0x10
        addi s9, s9, 0x8
        mulh s9, s9, t0
        sub a3, s10, s2
        add s2, s2, s10
        mul s10, a3, a2
        srai s10, s10, 0x10
        addi s10, s10, 0x8
        mulh s10, s10, t0
        sub a3, s11, s3
        add s3, s3, s11
        mul s11, a3, a2
        srai s11, s11, 0x10
        addi s11, s11, 0x8
        mulh s11, s11, t0
        sub a3, a4, s4
        add s4, s4, a4
        mul a4, a3, a2
        srai a4, a4, 0x10
        addi a4, a4, 0x8
        mulh a4, a4, t0
        sub a3, a5, s5
        add s5, s5, a5
        mul a5, a3, a2
        srai a5, a5, 0x10
        addi a5, a5, 0x8
        mulh a5, a5, t0
        sub a3, a6, s6
        add s6, s6, a6
        mul a6, a3, a2
        srai a6, a6, 0x10
        addi a6, a6, 0x8
        mulh a6, a6, t0
        sub a3, a7, s7
        add s7, s7, a7
        mul a7, a3, a2
        srai a7, a7, 0x10
        addi a7, a7, 0x8
        mulh a7, a7, t0
        mul s0, s0, t2
        srai s0, s0, 0x10
        addi s0, s0, 0x8
        mulh s0, s0, t0
        sh s0, 0x2(t4)
        sh s1, 0x6(t4)
        sh s2, 0xa(t4)
        sh s3, 0xe(t4)
        sh s4, 0x12(t4)
        sh s5, 0x16(t4)
        sh s6, 0x1a(t4)
        sh s7, 0x1e(t4)
        sh s8, 0x22(t4)
        sh s9, 0x26(t4)
        sh s10, 0x2a(t4)
        sh s11, 0x2e(t4)
        sh a4, 0x32(t4)
        sh a5, 0x36(t4)
        sh a6, 0x3a(t4)
        sh a7, 0x3e(t4)
        addi a1, a1, 0x3c
        addi t4, t4, 0x40
        bne t4, t3, .Lmlk_intt_rv32im_p1_loop
        lw s0, 0x0(a1)
        lw s1, 0x4(a1)
        lw s2, 0x8(a1)
        lw s3, 0xc(a1)
        lw s4, 0x10(a1)
        lw s5, 0x14(a1)
        lw s6, 0x18(a1)
        lui s7, 0x275f7
        addi s7, s7, -0x130
        mv t4, a0
        addi t3, a0, 0x40

.Lmlk_intt_rv32im_p2_loop:
        lh a4, 0x0(t4)
        lh a5, 0x40(t4)
        lh a6, 0x80(t4)
        lh a7, 0xc0(t4)
        lh s8, 0x100(t4)
        lh s9, 0x140(t4)
        lh s10, 0x180(t4)
        lh s11, 0x1c0(t4)
        sub a3, a5, a4
        add a4, a4, a5
        mul a5, a3, s0
        srai a5, a5, 0x10
        addi a5, a5, 0x8
        mulh a5, a5, t0
        sub a3, a7, a6
        add a6, a6, a7
        mul a7, a3, s1
        srai a7, a7, 0x10
        addi a7, a7, 0x8
        mulh a7, a7, t0
        sub a3, s9, s8
        add s8, s8, s9
        mul s9, a3, s2
        srai s9, s9, 0x10
        addi s9, s9, 0x8
        mulh s9, s9, t0
        sub a3, s11, s10
        add s10, s10, s11
        mul s11, a3, s3
        srai s11, s11, 0x10
        addi s11, s11, 0x8
        mulh s11, s11, t0
        sub a3, a6, a4
        add a4, a4, a6
        mul a6, a3, s4
        srai a6, a6, 0x10
        addi a6, a6, 0x8
        mulh a6, a6, t0
        sub a3, a7, a5
        add a5, a5, a7
        mul a7, a3, s4
        srai a7, a7, 0x10
        addi a7, a7, 0x8
        mulh a7, a7, t0
        sub a3, s10, s8
        add s8, s8, s10
        mul s10, a3, s5
        srai s10, s10, 0x10
        addi s10, s10, 0x8
        mulh s10, s10, t0
        sub a3, s11, s9
        add s9, s9, s11
        mul s11, a3, s5
        srai s11, s11, 0x10
        addi s11, s11, 0x8
        mulh s11, s11, t0
        sub a3, s8, a4
        add a4, a4, s8
        mul s8, a3, s6
        srai s8, s8, 0x10
        addi s8, s8, 0x8
        mulh s8, s8, t0
        sub a3, s9, a5
        add a5, a5, s9
        mul s9, a3, s6
        srai s9, s9, 0x10
        addi s9, s9, 0x8
        mulh s9, s9, t0
        sub a3, s10, a6
        add a6, a6, s10
        mul s10, a3, s6
        srai s10, s10, 0x10
        addi s10, s10, 0x8
        mulh s10, s10, t0
        sub a3, s11, a7
        add a7, a7, s11
        mul s11, a3, s6
        srai s11, s11, 0x10
        addi s11, s11, 0x8
        mulh s11, s11, t0
        mul a4, a4, s7
        srai a4, a4, 0x10
        addi a4, a4, 0x8
        mulh a4, a4, t0
        mul a5, a5, s7
        srai a5, a5, 0x10
        addi a5, a5, 0x8
        mulh a5, a5, t0
        mul a6, a6, s7
        srai a6, a6, 0x10
        addi a6, a6, 0x8
        mulh a6, a6, t0
        mul a7, a7, s7
        srai a7, a7, 0x10
        addi a7, a7, 0x8
        mulh a7, a7, t0
        mul s8, s8, s7
        srai s8, s8, 0x10
        addi s8, s8, 0x8
        mulh s8, s8, t0
        mul s9, s9, s7
        srai s9, s9, 0x10
        addi s9, s9, 0x8
        mulh s9, s9, t0
        mul s10, s10, s7
        srai s10, s10, 0x10
        addi s10, s10, 0x8
        mulh s10, s10, t0
        mul s11, s11, s7
        srai s11, s11, 0x10
        addi s11, s11, 0x8
        mulh s11, s11, t0
        sh a4, 0x0(t4)
        sh a5, 0x40(t4)
        sh a6, 0x80(t4)
        sh a7, 0xc0(t4)
        sh s8, 0x100(t4)
        sh s9, 0x140(t4)
        sh s10, 0x180(t4)
        sh s11, 0x1c0(t4)
        addi t4, t4, 0x2
        bne t4, t3, .Lmlk_intt_rv32im_p2_loop
        lw s0, 0x0(sp)
        .cfi_restore s0
        lw s1, 0x4(sp)
        .cfi_restore s1
        lw s2, 0x8(sp)
        .cfi_restore s2
        lw s3, 0xc(sp)
        .cfi_restore s3
        lw s4, 0x10(sp)
        .cfi_restore s4
        lw s5, 0x14(sp)
        .cfi_restore s5
        lw s6, 0x18(sp)
        .cfi_restore s6
        lw s7, 0x1c(sp)
        .cfi_restore s7
        lw s8, 0x20(sp)
        .cfi_restore s8
        lw s9, 0x24(sp)
        .cfi_restore s9
        lw s10, 0x28(sp)
        .cfi_restore s10
        lw s11, 0x2c(sp)
        .cfi_restore s11
        addi sp, sp, 0x30
        .cfi_adjust_cfa_offset -0x30
        ret
        .cfi_endproc

MLK_ASM_FN_SIZE(intt_rv32im_fastmul_asm)

        .option pop
#endif /* MLK_SYS_RISCV32_M && MLK_ARITH_BACKEND_RV32IM && \
          !MLK_CONFIG_MULTILEVEL_NO_SHARED && MLK_RV32IM_NEED_FASTMUL && \
          (!MLK_CONFIG_NO_ENCAPS_API || !MLK_CONFIG_NO_DECAPS_API) */

#if defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
