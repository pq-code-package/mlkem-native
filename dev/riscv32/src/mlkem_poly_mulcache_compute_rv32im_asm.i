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
 * RV32-IM ML-KEM multiplication cache -- shared kernel body.
 *
 * This file is #include'd by the thin wrapper
 * mlkem_poly_mulcache_compute_rv32im_asm.S.
 * It is not a standalone translation unit: the backend guard, the .global
 * directive, and the simpasm header/footer markers live in the wrapper.
 *
 * For a polynomial a in NTT domain and 0 <= i < 64, computes
 *
 *   cache[2i]   = a[4i+1] * zeta_i    mod q
 *   cache[2i+1] = a[4i+3] * (-zeta_i) mod q
 *
 * where zeta_i = zeta_{64+i} is the twiddle of block i of the last forward
 * NTT layer. These are the odd-coefficient products that the base
 * multiplication would otherwise recompute for every multiplication by a.
 * The Plantard constants of the zeta_i are consumed from
 * `mlk_rv32im_mulcache_zetas` in table order.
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
 * The second product uses the negated result, which lies in (-q/2, (q+1)/2].
 * Every input satisfies |a| < 2^15, so every output satisfies
 * |cache[j]| <= 1665 < q, the exclusive postcondition of the C/CBMC-facing
 * contract.
 */

/*****************************************************************
 * Register aliases
 *****************************************************************/

/* Arguments */
#define cache_ptr a0 /* base of int16_t cache[128]   */
#define in_ptr a1    /* base of int16_t a[256]       */
#define zeta_ptr a2  /* twiddle cursor               */

/* Working pointers */
#define data_end t3 /* end address for in_ptr       */

/* Coefficients and twiddle */
#define ca a3
#define cb a4
#define zeta a5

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

/*****************************************************************
 * Function
 *
 * The MLK_ASM_FN_SYMBOL(poly_mulcache_compute_rv32im_asm) entry label lives
 * in the wrapper .S file (next to its .global), so it is the first thing in
 * .text.
 *****************************************************************/

        /* q216 = q * 2^16 = 0x0D010000, for the `mulh` in plantard. */
        lui  q216, 0xD010

        addi data_end, in_ptr, 512        /* 256 * 2 B */
mlk_poly_mulcache_compute_rv32im_loop:
        lw   zeta, 0(zeta_ptr)
        lh   ca, 2(in_ptr)                /* a[4i+1] */
        lh   cb, 6(in_ptr)                /* a[4i+3] */
        /* Bounds: |ca|, |cb| < 2^15. */

        plantard ca, ca, zeta
        plantard cb, cb, zeta
        neg  cb, cb
        /* Bounds: |ca|, |cb| <= 1665. */

        sh   ca, 0(cache_ptr)
        sh   cb, 2(cache_ptr)

        addi zeta_ptr, zeta_ptr, 4
        addi cache_ptr, cache_ptr, 4
        addi in_ptr, in_ptr, 8
        bne  in_ptr, data_end, mlk_poly_mulcache_compute_rv32im_loop

        ret

/* To facilitate single-compilation-unit (SCU) builds, undefine all macros. */
#undef cache_ptr
#undef in_ptr
#undef zeta_ptr
#undef data_end
#undef ca
#undef cb
#undef zeta
#undef q216
