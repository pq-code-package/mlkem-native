/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/*
 * RV32-IM ML-KEM polynomial reduction, fast-multiplier variant.
 *
 * Thin wrapper: the kernel body is shared via mlkem_poly_reduce_rv32im_asm.i, which
 * computes the Plantard multiplication by q with a single `mulh` here.
 * `native/rv32im/fastmul.h` selects this wrapper.
 */

/*yaml
  Name: poly_reduce_rv32im_fastmul_asm
  Description: RV32IM ML-KEM polynomial reduction optimized for fast multipliers
  Signature: void mlk_poly_reduce_rv32im_fastmul_asm(int16_t r[256])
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
*/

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
 *   dev/riscv32/src/mlkem_poly_reduce_rv32im_asm.S using scripts/simpasm. Do not modify it directly.
 */

.text
.balign 4
.global mlk_poly_reduce_rv32im_fastmul_asm
mlk_poly_reduce_rv32im_fastmul_asm:

        .cfi_startproc
        lui t0, 0xd010
        lui a5, 0x1
        addi a5, a5, -0x2ff
        lui a4, 0x13b
        addi a4, a4, -0x49
        mv t2, a0
        addi t3, a0, 0x200

.Lmlk_poly_reduce_rv32im_loop:
        lh a2, 0x0(t2)
        mul a2, a2, a4
        srai a2, a2, 0x10
        addi a2, a2, 0x8
        mulh a2, a2, t0
        srai a3, a2, 0x1f
        and a3, a3, a5
        add a2, a2, a3
        sh a2, 0x0(t2)
        addi t2, t2, 0x2
        bne t2, t3, .Lmlk_poly_reduce_rv32im_loop
        ret
        .cfi_endproc

#if defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
