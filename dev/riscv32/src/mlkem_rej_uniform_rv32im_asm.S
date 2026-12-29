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
/* simpasm: header-end */

/*****************************************************************
 * Register aliases
 *****************************************************************/

/* Arguments */
#define r_ptr       a0
#define buf         a1
#define buflen      a2

/* Constants */
#define q           t0          /* MLKEM_Q = 3329                 */
#define mask        t1          /* 2^12 - 1 = 0xFFF               */

/* Pointers and limits */
#define out         a3          /* next output slot               */
#define buf_main    a4          /* buf + min(buflen, 372)         */
#define out_end     a5          /* r + 512                        */
#define buf_end     a6          /* buf + buflen                   */

/* Working set */
#define w0          t3
#define w1          t4
#define w2          t5
#define cand        t6
#define acc         a7          /* accept flag                    */

/*****************************************************************
 * Macros
 *****************************************************************/

/* accept_store:
 *
 * Store cand to *out and advance out by 2 if cand < q. Clobbers acc.
 */
.macro accept_store
        sltu  acc,  cand, q
        sh    cand, 0(out)
        slli  acc,  acc,  1
        add   out,  out,  acc
.endm

/* load_group:
 *
 * Load the next 12 bytes of buf into w0, w1, w2 and advance buf.
 */
.macro load_group
        lw    w0,  0(buf)
        lw    w1,  4(buf)
        lw    w2,  8(buf)
        addi  buf, buf, 12
.endm

/* candidate k:
 *
 * Extract candidate k (0..7) of the loaded group into cand: bits
 * 12k..12k+11 of the 96-bit little-endian value w2:w1:w0. The two
 * shifted parts of candidates 2 and 5 occupy disjoint bits, so add
 * combines them. Candidate 7 is the top 12 bits of w2 and needs no mask.
 */
.macro candidate k
.if \k == 0
        and   cand, w0, mask
.elseif \k == 1
        srli  cand, w0, 12
        and   cand, cand, mask
.elseif \k == 2
        srli  cand, w0, 24
        slli  acc,  w1, 8
        add   cand, cand, acc
        and   cand, cand, mask
.elseif \k == 3
        srli  cand, w1, 4
        and   cand, cand, mask
.elseif \k == 4
        srli  cand, w1, 16
        and   cand, cand, mask
.elseif \k == 5
        srli  cand, w1, 28
        slli  acc,  w2, 4
        add   cand, cand, acc
        and   cand, cand, mask
.elseif \k == 6
        srli  cand, w2, 8
        and   cand, cand, mask
.else
        srli  cand, w2, 20
.endif
.endm

/*****************************************************************
 * Function
 *****************************************************************/

        .text
        .global MLK_ASM_NAMESPACE(rej_uniform_rv32im_asm)
        .balign 4
MLK_ASM_FN_SYMBOL(rej_uniform_rv32im_asm)

        /* check-magic: 3329 == MLKEM_Q */
        li    q,    3329
        /* mask = 0xFFF */
        li    mask, 4095

        mv    out,     r_ptr
        addi  out_end, r_ptr, 512
        add   buf_end, buf, buflen
        /* 31 groups write at most 31 * 16 = 496 bytes */
        addi  w0,  zero, 372
        mv    w1,  buflen
        bgeu  w0,  buflen, mlk_rej_uniform_rv32im_main_len
        mv    w1,  w0
mlk_rej_uniform_rv32im_main_len:
        add   buf_main, buf, w1

mlk_rej_uniform_rv32im_loop:
        load_group
        candidate 0
        accept_store
        candidate 1
        accept_store
        candidate 2
        accept_store
        candidate 3
        accept_store
        candidate 4
        accept_store
        candidate 5
        accept_store
        candidate 6
        accept_store
        candidate 7
        accept_store
        bne   buf, buf_main, mlk_rej_uniform_rv32im_loop

        beq   buf, buf_end, mlk_rej_uniform_rv32im_done
mlk_rej_uniform_rv32im_tail:
        load_group
        candidate 0
        accept_store
        beq   out, out_end, mlk_rej_uniform_rv32im_done
        candidate 1
        accept_store
        beq   out, out_end, mlk_rej_uniform_rv32im_done
        candidate 2
        accept_store
        beq   out, out_end, mlk_rej_uniform_rv32im_done
        candidate 3
        accept_store
        beq   out, out_end, mlk_rej_uniform_rv32im_done
        candidate 4
        accept_store
        beq   out, out_end, mlk_rej_uniform_rv32im_done
        candidate 5
        accept_store
        beq   out, out_end, mlk_rej_uniform_rv32im_done
        candidate 6
        accept_store
        beq   out, out_end, mlk_rej_uniform_rv32im_done
        candidate 7
        accept_store
        beq   out, out_end, mlk_rej_uniform_rv32im_done
        bne   buf, buf_end, mlk_rej_uniform_rv32im_tail

mlk_rej_uniform_rv32im_done:
        sub   a0, out, r_ptr
        srli  a0, a0, 1
        ret

/* To facilitate single-compilation-unit (SCU) builds, undefine all macros.
 * Don't modify by hand -- this is auto-generated by scripts/autogen. */
#undef r_ptr
#undef buf
#undef buflen
#undef q
#undef mask
#undef out
#undef buf_main
#undef out_end
#undef buf_end
#undef w0
#undef w1
#undef w2
#undef cand
#undef acc

/* simpasm: footer-start */
        .option pop
#endif /* MLK_SYS_RISCV32_M && MLK_ARITH_BACKEND_RV32IM && \
          !MLK_CONFIG_MULTILEVEL_NO_SHARED */
