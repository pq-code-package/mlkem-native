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
 * RV32-IM ML-KEM inverse NTT -- shared kernel body.
 *
 * This file is #include'd by the thin wrapper mlkem_intt_rv32im_asm.S.
 * It is not a standalone translation unit: the backend guard, the .global
 * directive, and the simpasm header/footer markers live in the wrapper.
 *
 * Layered structure: 4+3, mirroring the forward NTT. Pass 1 merges C-layers
 * 7-4 on 16 coefficients 32*b + j + 2*i (0 <= i < 16) for each of the 8
 * blocks b and both offsets j in {0, 1}, loading each of the block's 15
 * twiddles just before use. Pass 2 merges C-layers 3-1 on 8 coefficients
 * j + 32*i (0 <= i < 8) for each of the 32 offsets j, with all 7 twiddles
 * held in registers, and applies the final scaling. Twiddles are consumed
 * from `mlk_rv32im_intt_zetas` in table order.
 *
 * The C reference uses the Gentleman-Sande butterfly
 *      a' = a + b
 *      b' = (b - a) * zeta
 * which is what `gs_bfly` computes, with zeta the plain twiddle.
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
 * Final scaling: every output is multiplied by m = 512 = 2^16 * 2^-7 mod q,
 * which folds in the 2^-7 of the inverse NTT and the Montgomery factor 2^16
 * of the C reference's output convention.
 *
 * Bounds: the input is an arbitrary int16 polynomial, |coefficient| < 2^15.
 * In a Gentleman-Sande layer, the sum output is bounded by the sum of the
 * input bounds and the product output by 1665.
 *
 *   Pass 1: after the four layers, the coefficient in lane i is the sum of
 *   at most 16 inputs if i = 0, and otherwise a sum of at most 8 Plantard
 *   products, hence bounded by 8*1665 = 13320. Lane 0, bounded by
 *   16*2^15 = 2^19, is reduced by a Plantard multiplication by m = 1, so all
 *   stored coefficients are bounded by 13320 < 2^15. The Plantard inputs are
 *   differences of two values bounded by 8*2^15, hence bounded by 2^19.
 *
 *   Pass 2: the inputs are bounded by B = 13320, so after the three layers
 *   every coefficient is bounded by 8*B = 106560 < 2^19, and so are the
 *   Plantard inputs of the butterflies and of the final scaling.
 *
 * The final scaling therefore leaves every coefficient in [-(q+1)/2, q/2),
 *
 *   |coefficient| <= 1665 < 8q = MLK_INVNTT_BOUND,
 *
 * the exclusive postcondition of the generic C and native inverse NTT
 * interfaces.
 */

/*****************************************************************
 * Register aliases
 *****************************************************************/

/* Arguments */
#define in_ptr a0   /* base of int16_t r[256]       */
#define zeta_ptr a1 /* twiddle cursor               */

/* Working pointers */
#define data t4     /* data cursor                  */
#define data_end t3 /* end address for data         */

/* Butterfly temporaries */
#define tw a2   /* pass-1 twiddle               */
#define diff a3 /* Gentleman-Sande difference   */

/* Plantard constants for the lane-0 reduction (m = 1) and the final
 * scaling (m = 512). */
#define red t2
#define scale s7

/* Constant q*2^16 for the `mulh` in plantard (caller-saved). */
#define q216 t0

/* Pass-1 coefficients */
#define p1c0 s0
#define p1c1 s1
#define p1c2 s2
#define p1c3 s3
#define p1c4 s4
#define p1c5 s5
#define p1c6 s6
#define p1c7 s7
#define p1c8 s8
#define p1c9 s9
#define p1c10 s10
#define p1c11 s11
#define p1c12 a4
#define p1c13 a5
#define p1c14 a6
#define p1c15 a7

/* Pass-2 coefficients and twiddles */
#define p2c0 a4
#define p2c1 a5
#define p2c2 a6
#define p2c3 a7
#define p2c4 s8
#define p2c5 s9
#define p2c6 s10
#define p2c7 s11
#define p2t0 s0
#define p2t1 s1
#define p2t2 s2
#define p2t3 s3
#define p2t4 s4
#define p2t5 s5
#define p2t6 s6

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

/* gs_bfly ra, rb, rc :
 *
 *   t  = rb - ra
 *   ra = ra + rb
 *   rb = plantard(t, rc)
 *
 * Gentleman-Sande butterfly. If |ra| <= A1 and |rb| <= A2 on entry, then
 * |ra| <= A1 + A2 and |rb| <= 1665 on exit. Clobbers: diff.
 */
.macro gs_bfly ra, rb, rc
        sub  diff, \rb, \ra
        add  \ra, \ra, \rb
        plantard \rb, diff, \rc
.endm

/* intt_pass1_group off :
 *
 * C-layers 7-4 on the 16 coefficients at byte offsets off + 4*i of `data`,
 * using the 15 twiddles of the current block at `zeta_ptr`, followed by the
 * reduction of lane 0. Inputs bounded by 2^15; outputs bounded by 13320.
 */
.macro intt_pass1_group off
        lh   p1c0, (\off + 0)(data)
        lh   p1c1, (\off + 4)(data)
        lh   p1c2, (\off + 8)(data)
        lh   p1c3, (\off + 12)(data)
        lh   p1c4, (\off + 16)(data)
        lh   p1c5, (\off + 20)(data)
        lh   p1c6, (\off + 24)(data)
        lh   p1c7, (\off + 28)(data)
        lh   p1c8, (\off + 32)(data)
        lh   p1c9, (\off + 36)(data)
        lh   p1c10, (\off + 40)(data)
        lh   p1c11, (\off + 44)(data)
        lh   p1c12, (\off + 48)(data)
        lh   p1c13, (\off + 52)(data)
        lh   p1c14, (\off + 56)(data)
        lh   p1c15, (\off + 60)(data)
        /* C-layer 7: distance 1, layer-7 blocks 8b..8b+7. */
        lw   tw, 0(zeta_ptr)
        gs_bfly p1c0, p1c1, tw
        lw   tw, 4(zeta_ptr)
        gs_bfly p1c2, p1c3, tw
        lw   tw, 8(zeta_ptr)
        gs_bfly p1c4, p1c5, tw
        lw   tw, 12(zeta_ptr)
        gs_bfly p1c6, p1c7, tw
        lw   tw, 16(zeta_ptr)
        gs_bfly p1c8, p1c9, tw
        lw   tw, 20(zeta_ptr)
        gs_bfly p1c10, p1c11, tw
        lw   tw, 24(zeta_ptr)
        gs_bfly p1c12, p1c13, tw
        lw   tw, 28(zeta_ptr)
        gs_bfly p1c14, p1c15, tw
        /* C-layer 6: distance 2, layer-6 blocks 4b..4b+3. */
        lw   tw, 32(zeta_ptr)
        gs_bfly p1c0, p1c2, tw
        gs_bfly p1c1, p1c3, tw
        lw   tw, 36(zeta_ptr)
        gs_bfly p1c4, p1c6, tw
        gs_bfly p1c5, p1c7, tw
        lw   tw, 40(zeta_ptr)
        gs_bfly p1c8, p1c10, tw
        gs_bfly p1c9, p1c11, tw
        lw   tw, 44(zeta_ptr)
        gs_bfly p1c12, p1c14, tw
        gs_bfly p1c13, p1c15, tw
        /* C-layer 5: distance 4, layer-5 blocks 2b, 2b+1. */
        lw   tw, 48(zeta_ptr)
        gs_bfly p1c0, p1c4, tw
        gs_bfly p1c1, p1c5, tw
        gs_bfly p1c2, p1c6, tw
        gs_bfly p1c3, p1c7, tw
        lw   tw, 52(zeta_ptr)
        gs_bfly p1c8, p1c12, tw
        gs_bfly p1c9, p1c13, tw
        gs_bfly p1c10, p1c14, tw
        gs_bfly p1c11, p1c15, tw
        /* C-layer 4: distance 8, layer-4 block b. */
        lw   tw, 56(zeta_ptr)
        gs_bfly p1c0, p1c8, tw
        gs_bfly p1c1, p1c9, tw
        gs_bfly p1c2, p1c10, tw
        gs_bfly p1c3, p1c11, tw
        gs_bfly p1c4, p1c12, tw
        gs_bfly p1c5, p1c13, tw
        gs_bfly p1c6, p1c14, tw
        gs_bfly p1c7, p1c15, tw
        /* Lane 0 is the only one above 13320; reduce it. */
        plantard p1c0, p1c0, red
        sh   p1c0, (\off + 0)(data)
        sh   p1c1, (\off + 4)(data)
        sh   p1c2, (\off + 8)(data)
        sh   p1c3, (\off + 12)(data)
        sh   p1c4, (\off + 16)(data)
        sh   p1c5, (\off + 20)(data)
        sh   p1c6, (\off + 24)(data)
        sh   p1c7, (\off + 28)(data)
        sh   p1c8, (\off + 32)(data)
        sh   p1c9, (\off + 36)(data)
        sh   p1c10, (\off + 40)(data)
        sh   p1c11, (\off + 44)(data)
        sh   p1c12, (\off + 48)(data)
        sh   p1c13, (\off + 52)(data)
        sh   p1c14, (\off + 56)(data)
        sh   p1c15, (\off + 60)(data)
.endm

/* intt_pass2 :
 *
 * C-layers 3-1 on the 8 coefficients at byte offsets 64*i of `data`,
 * followed by the final scaling. Inputs bounded by 13320; outputs in
 * [-(q+1)/2, q/2).
 */
.macro intt_pass2
        lh   p2c0, 0(data)
        lh   p2c1, 64(data)
        lh   p2c2, 128(data)
        lh   p2c3, 192(data)
        lh   p2c4, 256(data)
        lh   p2c5, 320(data)
        lh   p2c6, 384(data)
        lh   p2c7, 448(data)
        /* C-layer 3: distance 1, layer-3 blocks 0..3. */
        gs_bfly p2c0, p2c1, p2t0
        gs_bfly p2c2, p2c3, p2t1
        gs_bfly p2c4, p2c5, p2t2
        gs_bfly p2c6, p2c7, p2t3
        /* C-layer 2: distance 2, layer-2 blocks 0, 1. */
        gs_bfly p2c0, p2c2, p2t4
        gs_bfly p2c1, p2c3, p2t4
        gs_bfly p2c4, p2c6, p2t5
        gs_bfly p2c5, p2c7, p2t5
        /* C-layer 1: distance 4, layer-1 block 0. */
        gs_bfly p2c0, p2c4, p2t6
        gs_bfly p2c1, p2c5, p2t6
        gs_bfly p2c2, p2c6, p2t6
        gs_bfly p2c3, p2c7, p2t6
        /* Final scaling by 512. */
        plantard p2c0, p2c0, scale
        plantard p2c1, p2c1, scale
        plantard p2c2, p2c2, scale
        plantard p2c3, p2c3, scale
        plantard p2c4, p2c4, scale
        plantard p2c5, p2c5, scale
        plantard p2c6, p2c6, scale
        plantard p2c7, p2c7, scale
        sh   p2c0, 0(data)
        sh   p2c1, 64(data)
        sh   p2c2, 128(data)
        sh   p2c3, 192(data)
        sh   p2c4, 256(data)
        sh   p2c5, 320(data)
        sh   p2c6, 384(data)
        sh   p2c7, 448(data)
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
 * The MLK_ASM_FN_SYMBOL(intt_rv32im_asm) entry label lives in the wrapper
 * .S file (next to its .global), so it is the first thing in .text.
 *****************************************************************/

        save_regs

        /* q216 = q * 2^16 = 0x0D010000, for the `mulh` in plantard. */
        lui  q216, 0xD010

        /* Plantard constant for m = 1. */
        /* check-magic: 1290167 == signed_mod(signed_mod(-2**32, MLKEM_Q) * pow(MLKEM_Q, -1, 2**32), 2**32) */
        li   red, 1290167

        /***************************************************
         * Pass 1: C-layers 7-4.
         *   8 iterations over the 64 B blocks b, each processing the
         *   offsets j = 0 and j = 1 with the block's 15 twiddles.
         *   Input bound 2^15; output bound 13320.
         ***************************************************/
        mv   data, in_ptr
        addi data_end, in_ptr, 512
mlk_intt_rv32im_p1_loop:
        intt_pass1_group 0
        intt_pass1_group 2
        addi zeta_ptr, zeta_ptr, 60
        addi data, data, 64
        bne  data, data_end, mlk_intt_rv32im_p1_loop

        /***************************************************
         * Pass 2: C-layers 3-1 and final scaling.
         *   32 iterations over the offsets j, stride 64 B.
         *   Input bound 13320; output in [-(q+1)/2, q/2).
         ***************************************************/
        lw   p2t0, 0(zeta_ptr)
        lw   p2t1, 4(zeta_ptr)
        lw   p2t2, 8(zeta_ptr)
        lw   p2t3, 12(zeta_ptr)
        lw   p2t4, 16(zeta_ptr)
        lw   p2t5, 20(zeta_ptr)
        lw   p2t6, 24(zeta_ptr)
        /* Plantard constant for m = 512. */
        /* check-magic: 660565712 == signed_mod(signed_mod(512 * -2**32, MLKEM_Q) * pow(MLKEM_Q, -1, 2**32), 2**32) */
        li   scale, 660565712
        mv   data, in_ptr
        addi data_end, in_ptr, 64         /* 32 * 2 B */
mlk_intt_rv32im_p2_loop:
        intt_pass2
        addi data, data, 2
        bne  data, data_end, mlk_intt_rv32im_p2_loop

        restore_regs
        ret

/* To facilitate single-compilation-unit (SCU) builds, undefine all macros. */
#undef in_ptr
#undef zeta_ptr
#undef data
#undef data_end
#undef tw
#undef diff
#undef red
#undef scale
#undef q216
#undef p1c0
#undef p1c1
#undef p1c2
#undef p1c3
#undef p1c4
#undef p1c5
#undef p1c6
#undef p1c7
#undef p1c8
#undef p1c9
#undef p1c10
#undef p1c11
#undef p1c12
#undef p1c13
#undef p1c14
#undef p1c15
#undef p2c0
#undef p2c1
#undef p2c2
#undef p2c3
#undef p2c4
#undef p2c5
#undef p2c6
#undef p2c7
#undef p2t0
#undef p2t1
#undef p2t2
#undef p2t3
#undef p2t4
#undef p2t5
#undef p2t6
