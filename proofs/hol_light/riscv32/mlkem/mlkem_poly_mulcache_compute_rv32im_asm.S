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
 *   dev/riscv32/src/mlkem_poly_mulcache_compute_rv32im_asm.S using scripts/simpasm. Do not modify it directly.
 */

.text
.balign 4
.global mlk_poly_mulcache_compute_rv32im_fastmul_asm
mlk_poly_mulcache_compute_rv32im_fastmul_asm:

        .cfi_startproc
        lui t0, 0xd010
        addi t3, a1, 0x200

.Lmlk_poly_mulcache_compute_rv32im_loop:
        lw a5, 0x0(a2)
        lh a3, 0x2(a1)
        lh a4, 0x6(a1)
        mul a3, a3, a5
        srai a3, a3, 0x10
        addi a3, a3, 0x8
        mulh a3, a3, t0
        mul a4, a4, a5
        srai a4, a4, 0x10
        addi a4, a4, 0x8
        mulh a4, a4, t0
        neg a4, a4
        sh a3, 0x0(a0)
        sh a4, 0x2(a0)
        addi a2, a2, 0x4
        addi a0, a0, 0x4
        addi a1, a1, 0x8
        bne a1, t3, .Lmlk_poly_mulcache_compute_rv32im_loop
        ret
        .cfi_endproc

#if defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
