/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/* References
 * ==========
 *
 * - [ImprovedPlantard]
 *   Yet Another Improvement of Plantard Arithmetic for Faster Kyber on Low-End
 *   32-bit IoT Devices
 *   Huang, Zhao, Zhang, Dai, Zhou, Cheung, Koç, Chen
 *   https://arxiv.org/abs/2309.00440
 *
 * - [Plantard21]
 *   Efficient Word Size Modular Arithmetic
 *   Thomas Plantard
 *   https://doi.org/10.1109/TETC.2021.3073475
 */

/*
 * RV32-IM ML-KEM forward NTT -- shared kernel body.
 *
 * This file is #include'd by the thin wrapper mlkem_ntt_rv32im_asm.S.
 * It is not a standalone translation unit: the backend guard, the .global
 * directive, and the simpasm header/footer markers live in the wrapper.
 *
 * Layered structure: 3+4. Pass 1 merges C-layers 1-3 on 8 coefficients
 * j + 32*i (0 <= i < 8) for each of the 32 offsets j, with all 7 twiddles
 * held in registers. Pass 2 merges C-layers 4-7 on 16 coefficients
 * 32*b + j + 2*i (0 <= i < 16) for each of the 8 blocks b and both offsets
 * j in {0, 1}, loading each of the block's 15 twiddles just before use.
 * Twiddles are consumed from `mlk_rv32im_ntt_zetas` in table order.
 *
 * Modular arithmetic: Plantard multiplication by a constant
 * @[Plantard21] in the signed variant with enlarged input range of
 * @[ImprovedPlantard, Algorithm 3], for q = MLKEM_Q = 3329, l = 16 and alpha
 * = 3. To multiply by m modulo q, the constant is
 *
 *   c = b * q^-1 mod^+- 2^32,   b = m * (-2^32) mod^+- q,   |b| <= q/2,
 *
 * and the `plantard` macro computes, for an input a,
 *
 *   t = (a * c) mod^+- 2^32         (`mul`)
 *   t = floor(t / 2^16) + 2^alpha   (`srai`, `addi`)
 *   r = floor(t * q / 2^16)         (`mulh` by q*2^16)
 *
 * As shown in @[ImprovedPlantard], r == a * b * (-2^-32) == a * m (mod q) and
 *
 *   -(q+1)/2 <= r < q/2,   in particular |r| <= 1665 < q,
 *
 * provided q*2^16 - q*2^19 <= a*b < 2^32 - q*2^19. Since |b| <= q/2, this
 * holds whenever |a| <= 2^19, which is the case at every call below.
 *
 * The second step only depends on t, with |t| <= 2^15 + 2^3, so t*q fits
 * signed 32-bit, and the `mulh` by q*2^16 (q*2^16 < 2^31) computes
 * floor(t*q/2^16) exactly.
 *
 * Bounds: the input satisfies |coefficient| < q. Every Cooley-Tukey layer
 * adds or subtracts one Plantard product of absolute value at most
 * (q+1)/2 = 1665, so after k layers |coefficient| < q + 1665*k. After all
 * seven layers,
 *
 *   |coefficient| < q + 7*1665 = 14984 < 8q = MLK_NTT_BOUND,
 *
 * the exclusive postcondition of the generic C and native NTT interfaces.
 * In particular, every Plantard input is below 2^15 in absolute value and
 * every coefficient fits int16_t between the passes.
 *
 * The result is in the plain domain (no Montgomery factor), as for the C NTT.
 */

/*****************************************************************
 * Register aliases (RV32 GAS lacks `.req`; use cpp #defines).
 *****************************************************************/

/* Arguments */
#define in_ptr a0   /* base of int16_t r[256]       */
#define zeta_ptr a1 /* twiddle cursor               */

/* Working pointers */
#define data t4     /* data cursor                  */
#define data_end t3 /* end address for data         */

/* Butterfly temporaries */
#define tw a2   /* pass-2 twiddle               */
#define prod a3 /* Plantard product             */

/* Constant q*2^16 for the `mulh` in plantard (caller-saved). */
#define q216 t0

/* Pass-1 coefficients and twiddles */
#define p1c0 a4
#define p1c1 a5
#define p1c2 a6
#define p1c3 a7
#define p1c4 s8
#define p1c5 s9
#define p1c6 s10
#define p1c7 s11
#define p1t0 s0
#define p1t1 s1
#define p1t2 s2
#define p1t3 s3
#define p1t4 s4
#define p1t5 s5
#define p1t6 s6

/* Pass-2 coefficients */
#define p2c0 s0
#define p2c1 s1
#define p2c2 s2
#define p2c3 s3
#define p2c4 s4
#define p2c5 s5
#define p2c6 s6
#define p2c7 s7
#define p2c8 s8
#define p2c9 s9
#define p2c10 s10
#define p2c11 s11
#define p2c12 a4
#define p2c13 a5
#define p2c14 a6
#define p2c15 a7

/*****************************************************************
 * Macros
 *****************************************************************/

/* plantard rd, ra, rc :
 *
 *   rd == ra * m (mod q), with -(q+1)/2 <= rd < q/2,
 *
 * for the Plantard constant rc of the multiplier m and |ra| <= 2^19; see the
 * file header. rd may equal ra, but must differ from rc.
 */
.macro plantard rd, ra, rc
        mul   \rd, \ra, \rc       /* t = (a * c) mod^+- 2^32   */
        srai  \rd, \rd, 16        /* t = floor(t / 2^16)       */
        addi  \rd, \rd, 8         /* t = t + 2^alpha           */
        mulh  \rd, \rd, q216      /* r = floor(t*q*2^16 / 2^32) */
.endm

/* ct_bfly ra, rb, rc :
 *
 *   t  = plantard(rb, rc)
 *   rb = ra - t
 *   ra = ra + t
 *
 * Cooley-Tukey butterfly. If |ra|, |rb| < A on entry, both outputs are
 * bounded by A + 1665. Clobbers: prod.
 */
.macro ct_bfly ra, rb, rc
        plantard prod, \rb, \rc
        sub  \rb, \ra, prod
        add  \ra, \ra, prod
.endm

/* ntt_pass1 :
 *
 * C-layers 1-3 on the 8 coefficients at byte offsets 64*i of `data`.
 * If the inputs are bounded by q, the outputs are bounded by q + 3*1665.
 */
.macro ntt_pass1
        lh   p1c0, 0(data)
        lh   p1c1, 64(data)
        lh   p1c2, 128(data)
        lh   p1c3, 192(data)
        lh   p1c4, 256(data)
        lh   p1c5, 320(data)
        lh   p1c6, 384(data)
        lh   p1c7, 448(data)
        /* C-layer 1: distance 4, layer-1 block 0. */
        ct_bfly p1c0, p1c4, p1t0
        ct_bfly p1c1, p1c5, p1t0
        ct_bfly p1c2, p1c6, p1t0
        ct_bfly p1c3, p1c7, p1t0
        /* C-layer 2: distance 2, layer-2 blocks 0, 1. */
        ct_bfly p1c0, p1c2, p1t1
        ct_bfly p1c1, p1c3, p1t1
        ct_bfly p1c4, p1c6, p1t2
        ct_bfly p1c5, p1c7, p1t2
        /* C-layer 3: distance 1, layer-3 blocks 0..3. */
        ct_bfly p1c0, p1c1, p1t3
        ct_bfly p1c2, p1c3, p1t4
        ct_bfly p1c4, p1c5, p1t5
        ct_bfly p1c6, p1c7, p1t6
        sh   p1c0, 0(data)
        sh   p1c1, 64(data)
        sh   p1c2, 128(data)
        sh   p1c3, 192(data)
        sh   p1c4, 256(data)
        sh   p1c5, 320(data)
        sh   p1c6, 384(data)
        sh   p1c7, 448(data)
.endm

/* ntt_pass2_group off :
 *
 * C-layers 4-7 on the 16 coefficients at byte offsets off + 4*i of `data`,
 * using the 15 twiddles of the current block at `zeta_ptr`. If the inputs
 * are bounded by q + 3*1665, the outputs are bounded by q + 7*1665.
 */
.macro ntt_pass2_group off
        lh   p2c0, (\off + 0)(data)
        lh   p2c1, (\off + 4)(data)
        lh   p2c2, (\off + 8)(data)
        lh   p2c3, (\off + 12)(data)
        lh   p2c4, (\off + 16)(data)
        lh   p2c5, (\off + 20)(data)
        lh   p2c6, (\off + 24)(data)
        lh   p2c7, (\off + 28)(data)
        lh   p2c8, (\off + 32)(data)
        lh   p2c9, (\off + 36)(data)
        lh   p2c10, (\off + 40)(data)
        lh   p2c11, (\off + 44)(data)
        lh   p2c12, (\off + 48)(data)
        lh   p2c13, (\off + 52)(data)
        lh   p2c14, (\off + 56)(data)
        lh   p2c15, (\off + 60)(data)
        /* C-layer 4: distance 8, layer-4 block b. */
        lw   tw, 0(zeta_ptr)
        ct_bfly p2c0, p2c8, tw
        ct_bfly p2c1, p2c9, tw
        ct_bfly p2c2, p2c10, tw
        ct_bfly p2c3, p2c11, tw
        ct_bfly p2c4, p2c12, tw
        ct_bfly p2c5, p2c13, tw
        ct_bfly p2c6, p2c14, tw
        ct_bfly p2c7, p2c15, tw
        /* C-layer 5: distance 4, layer-5 blocks 2b, 2b+1. */
        lw   tw, 4(zeta_ptr)
        ct_bfly p2c0, p2c4, tw
        ct_bfly p2c1, p2c5, tw
        ct_bfly p2c2, p2c6, tw
        ct_bfly p2c3, p2c7, tw
        lw   tw, 8(zeta_ptr)
        ct_bfly p2c8, p2c12, tw
        ct_bfly p2c9, p2c13, tw
        ct_bfly p2c10, p2c14, tw
        ct_bfly p2c11, p2c15, tw
        /* C-layer 6: distance 2, layer-6 blocks 4b..4b+3. */
        lw   tw, 12(zeta_ptr)
        ct_bfly p2c0, p2c2, tw
        ct_bfly p2c1, p2c3, tw
        lw   tw, 16(zeta_ptr)
        ct_bfly p2c4, p2c6, tw
        ct_bfly p2c5, p2c7, tw
        lw   tw, 20(zeta_ptr)
        ct_bfly p2c8, p2c10, tw
        ct_bfly p2c9, p2c11, tw
        lw   tw, 24(zeta_ptr)
        ct_bfly p2c12, p2c14, tw
        ct_bfly p2c13, p2c15, tw
        /* C-layer 7: distance 1, layer-7 blocks 8b..8b+7. */
        lw   tw, 28(zeta_ptr)
        ct_bfly p2c0, p2c1, tw
        lw   tw, 32(zeta_ptr)
        ct_bfly p2c2, p2c3, tw
        lw   tw, 36(zeta_ptr)
        ct_bfly p2c4, p2c5, tw
        lw   tw, 40(zeta_ptr)
        ct_bfly p2c6, p2c7, tw
        lw   tw, 44(zeta_ptr)
        ct_bfly p2c8, p2c9, tw
        lw   tw, 48(zeta_ptr)
        ct_bfly p2c10, p2c11, tw
        lw   tw, 52(zeta_ptr)
        ct_bfly p2c12, p2c13, tw
        lw   tw, 56(zeta_ptr)
        ct_bfly p2c14, p2c15, tw
        sh   p2c0, (\off + 0)(data)
        sh   p2c1, (\off + 4)(data)
        sh   p2c2, (\off + 8)(data)
        sh   p2c3, (\off + 12)(data)
        sh   p2c4, (\off + 16)(data)
        sh   p2c5, (\off + 20)(data)
        sh   p2c6, (\off + 24)(data)
        sh   p2c7, (\off + 28)(data)
        sh   p2c8, (\off + 32)(data)
        sh   p2c9, (\off + 36)(data)
        sh   p2c10, (\off + 40)(data)
        sh   p2c11, (\off + 44)(data)
        sh   p2c12, (\off + 48)(data)
        sh   p2c13, (\off + 52)(data)
        sh   p2c14, (\off + 56)(data)
        sh   p2c15, (\off + 60)(data)
.endm

/* Save/restore the ILP32 ABI callee-saved registers s0..s11 used below. The
 * 48-byte frame preserves the required 16-byte stack alignment. */
.macro save_regs
        addi sp, sp, -48
        sw   s0, 0(sp)
        sw   s1, 4(sp)
        sw   s2, 8(sp)
        sw   s3, 12(sp)
        sw   s4, 16(sp)
        sw   s5, 20(sp)
        sw   s6, 24(sp)
        sw   s7, 28(sp)
        sw   s8, 32(sp)
        sw   s9, 36(sp)
        sw   s10, 40(sp)
        sw   s11, 44(sp)
.endm

.macro restore_regs
        lw   s0, 0(sp)
        lw   s1, 4(sp)
        lw   s2, 8(sp)
        lw   s3, 12(sp)
        lw   s4, 16(sp)
        lw   s5, 20(sp)
        lw   s6, 24(sp)
        lw   s7, 28(sp)
        lw   s8, 32(sp)
        lw   s9, 36(sp)
        lw   s10, 40(sp)
        lw   s11, 44(sp)
        addi sp, sp, 48
.endm

/*****************************************************************
 * Function
 *
 * The MLK_ASM_FN_SYMBOL(ntt_rv32im_asm) entry label lives in the wrapper
 * .S file (next to its .global), so it is the first thing in .text.
 *****************************************************************/

        save_regs

        /* q216 = q * 2^16 = 0x0D010000, for the `mulh` in plantard. */
        lui  q216, 0xD010

        /***************************************************
         * Pass 1: C-layers 1-3.
         *   32 iterations over the offsets j, stride 64 B.
         *   Input bound q; output bound q + 3*1665.
         ***************************************************/
        lw   p1t0, 0(zeta_ptr)
        lw   p1t1, 4(zeta_ptr)
        lw   p1t2, 8(zeta_ptr)
        lw   p1t3, 12(zeta_ptr)
        lw   p1t4, 16(zeta_ptr)
        lw   p1t5, 20(zeta_ptr)
        lw   p1t6, 24(zeta_ptr)
        addi zeta_ptr, zeta_ptr, 28
        mv   data, in_ptr
        addi data_end, in_ptr, 64         /* 32 * 2 B */
mlk_ntt_rv32im_p1_loop:
        ntt_pass1
        addi data, data, 2
        bne  data, data_end, mlk_ntt_rv32im_p1_loop

        /***************************************************
         * Pass 2: C-layers 4-7.
         *   8 iterations over the 64 B blocks b, each processing the
         *   offsets j = 0 and j = 1 with the block's 15 twiddles.
         *   Input bound q + 3*1665; output bound q + 7*1665 < 8q.
         ***************************************************/
        mv   data, in_ptr
        addi data_end, in_ptr, 512
mlk_ntt_rv32im_p2_loop:
        ntt_pass2_group 0
        ntt_pass2_group 2
        addi zeta_ptr, zeta_ptr, 60
        addi data, data, 64
        bne  data, data_end, mlk_ntt_rv32im_p2_loop

        restore_regs
        ret

/* To facilitate single-compilation-unit (SCU) builds, undefine all macros. */
#undef in_ptr
#undef zeta_ptr
#undef data
#undef data_end
#undef tw
#undef prod
#undef q216
#undef p1c0
#undef p1c1
#undef p1c2
#undef p1c3
#undef p1c4
#undef p1c5
#undef p1c6
#undef p1c7
#undef p1t0
#undef p1t1
#undef p1t2
#undef p1t3
#undef p1t4
#undef p1t5
#undef p1t6
#undef p2c0
#undef p2c1
#undef p2c2
#undef p2c3
#undef p2c4
#undef p2c5
#undef p2c6
#undef p2c7
#undef p2c8
#undef p2c9
#undef p2c10
#undef p2c11
#undef p2c12
#undef p2c13
#undef p2c14
#undef p2c15
