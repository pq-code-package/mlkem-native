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
 * RV32-IM ML-KEM polynomial reduction -- shared kernel body.
 *
 * This file is #include'd by the thin wrapper mlkem_poly_reduce_rv32im_asm.S.
 * It is not a standalone translation unit: the backend guard, the .global
 * directive, and the simpasm header/footer markers live in the wrapper.
 *
 * Maps every coefficient of an int16 polynomial to its unsigned canonical
 * representative in [0, q-1].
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
 * Here m = 1. Every input satisfies |a| < 2^15, so the Plantard result r
 * satisfies r == a (mod q) and -(q+1)/2 <= r < q/2. Adding q if r is
 * negative yields the canonical representative in [0, q-1] required by the
 * C/CBMC-facing contract.
 */

/*****************************************************************
 * Register aliases
 *****************************************************************/

/* Arguments */
#define in_ptr a0 /* base of int16_t r[256]       */

/* Working pointers */
#define data t2     /* data cursor                  */
#define data_end t3 /* end address                  */

/* Coefficient and temporaries */
#define ca a2
#define mask a3

/* Constants */
#define red a4 /* Plantard constant for m = 1  */
#define q a5   /* MLKEM_Q = 3329               */

/* Constant q*2^16 for the `mulh` in plantard (caller-saved). */
#define q216 t0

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

/* cadd_q ra, rt :
 *
 *   ra = ra + q if ra < 0, else ra. Clobbers: rt.
 *
 * For -(q+1)/2 <= ra < q/2, this gives 0 <= ra <= q-1. The sign mask of ra
 * selects whether q is added, without branches.
 */
.macro cadd_q ra, rt
        srai  \rt, \ra, 31        /* mask = (ra < 0) ? -1 : 0  */
        and   \rt, \rt, q         /* q or 0                    */
        add   \ra, \ra, \rt
.endm

/*****************************************************************
 * Function
 *
 * The MLK_ASM_FN_SYMBOL(poly_reduce_rv32im_asm) entry label lives in the
 * wrapper .S file (next to its .global), so it is the first thing in .text.
 *****************************************************************/

        /* q216 = q * 2^16 = 0x0D010000, for the `mulh` in plantard. */
        lui  q216, 0xD010
        /* check-magic: 3329 == MLKEM_Q */
        li   q, 3329
        /* Plantard constant for m = 1. */
        /* check-magic: 1290167 == signed_mod(signed_mod(-2**32, MLKEM_Q) * pow(MLKEM_Q, -1, 2**32), 2**32) */
        li   red, 1290167

        mv   data, in_ptr
        addi data_end, in_ptr, 512        /* 256 * 2 B */
mlk_poly_reduce_rv32im_loop:
        lh   ca, 0(data)
        /* Bounds: |ca| < 2^15. */
        plantard ca, ca, red
        /* Bounds: -(q+1)/2 <= ca < q/2. */
        cadd_q ca, mask
        /* Bounds: 0 <= ca <= q-1. */
        sh   ca, 0(data)
        addi data, data, 2
        bne  data, data_end, mlk_poly_reduce_rv32im_loop

        ret

/* To facilitate single-compilation-unit (SCU) builds, undefine all macros. */
#undef in_ptr
#undef data
#undef data_end
#undef ca
#undef mask
#undef red
#undef q
#undef q216
