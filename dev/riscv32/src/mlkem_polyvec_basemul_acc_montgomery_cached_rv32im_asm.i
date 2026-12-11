/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/*
 * RV32-IM ML-KEM polynomial-vector base multiplication -- shared kernel body.
 *
 * This file is #include'd by the thin wrapper .S files
 *   mlkem_polyvec_basemul_acc_montgomery_cached_k{2,3,4}_rv32im_asm.S
 * which #define MLK_RV32IM_INTERNAL_BASEMUL_K to the vector length before
 * the include. It is not a standalone translation unit: the backend guard,
 * the .global directive, and the simpasm header/footer markers live in the
 * wrappers.
 *
 * For vectors a, b of K polynomials in NTT domain and the multiplication
 * cache of b, computes for 0 <= i < 128
 *
 *   t0 = sum_k a_k[2i] * b_k[2i]   + a_k[2i+1] * cache_k[i]
 *   t1 = sum_k a_k[2i] * b_k[2i+1] + a_k[2i+1] * b_k[2i]
 *   r[2i]   = t0 * 2^-16 mod q
 *   r[2i+1] = t1 * 2^-16 mod q.
 *
 * The factor 2^-16 matches the Montgomery reduction of the C reference.
 *
 * Bounds: the C/CBMC-facing contract gives 0 <= a_k[j] < 2^12; b and the
 * cache are arbitrary int16 values. Each product is therefore below 2^27 in
 * absolute value and |t0|, |t1| < 2K * 2^27 <= 2^30, so the accumulation
 * does not overflow signed int32.
 *
 * Modular arithmetic: Barrett multiplication by the constant
 * f = 2^-16 mod q = 169 with w = round(f*R/q), R = 2^32, as in the NTT:
 *
 *   t = floor(a*w/R)
 *   r = a*f - t*q.
 *
 * Writing a*w/R = a*f/q + epsilon, |w-f*R/q| <= 1/2 and |a| < 2^30 give
 * |epsilon| < 1/8, so r lies strictly between -q/8 and 9q/8. This is far
 * below R/2, so r is recovered exactly from its signed low word, and it fits
 * int16. The C/CBMC-facing contract does not constrain the output.
 */

/*****************************************************************
 * Register aliases
 *****************************************************************/

/* Arguments */
#define r_ptr a0 /* base of int16_t r[256]          */
#define a_ptr a1 /* base of int16_t a[K * 256]      */
#define b_ptr a2 /* base of int16_t b[K * 256]      */
#define c_ptr a3 /* base of int16_t b_cache[K * 128] */

/* Working pointers / counters */
#define r_end t3 /* end address for r_ptr           */

/* Accumulators and temporaries (caller-saved) */
#define acc0 a4
#define acc1 a5
#define a0v a6
#define a1v a7
#define b0v t1
#define b1v t2
#define cv t4
#define tmp0 t5
#define tmp1 t6

/* Constants (callee-saved) */
#define f s0   /* 2^-16 mod q = 169               */
#define f_w s1 /* round(f * 2^32 / q)             */

/* Constant q register for mul_q_sub. t0 is caller-saved and otherwise
 * unused, so no extra save/restore is needed. */
#define q t0 /* MLKEM_Q = 3329               */

/*****************************************************************
 * Macros
 *****************************************************************/

/* mul_q_sub rd, rt :
 *
 *   rd = rd - low(rt*q)  (mod R), clobbering rt.
 *
 * The Barrett bounds at each call show that this is also the signed
 * full-width result.
 */
.macro mul_q_sub rd, rt
        mul  \rt, \rt, q          /* low(rt * q)               */
        sub  \rd, \rd, \rt
.endm

/* barrett rd, ra, rzeta, rw, rt :
 *
 *   rd == ra*rzeta (mod q), with -q/8 < rd < 9q/8 for |ra| < 2^30.
 *   Clobbers: rt.
 *
 * `mulh` is the signed floor t = floor(ra*rw/R). The file-header argument
 * bounds the full-width difference ra*rzeta-t*q, so its signed low word is
 * the same integer. `mul` and `mul_q_sub` compute that low word.
 */
.macro barrett rd, ra, rzeta, rw, rt
        mulh  \rt, \ra, \rw       /* t   = hi(ra * w)          */
        mul   \rd, \ra, \rzeta    /* azl = low(ra * zeta)      */
        mul_q_sub \rd, \rt        /* rd  = azl - low(t * q)    */
.endm

/* basemul_acc k :
 *
 * Accumulates the k-th vector entry's contribution to the pair i, with
 * a_ptr, b_ptr pointing at coefficient 2i of the entry 0 polynomials and
 * c_ptr at cache entry i. Polynomials are 512 B apart, caches 256 B.
 */
.macro basemul_acc k
        lh   a0v, (512*\k + 0)(a_ptr)
        lh   a1v, (512*\k + 2)(a_ptr)
        lh   b0v, (512*\k + 0)(b_ptr)
        lh   b1v, (512*\k + 2)(b_ptr)
        lh   cv,  (256*\k)(c_ptr)
        mul  tmp0, a0v, b0v
        add  acc0, acc0, tmp0
        mul  tmp0, a1v, cv
        add  acc0, acc0, tmp0
        mul  tmp0, a0v, b1v
        add  acc1, acc1, tmp0
        mul  tmp0, a1v, b0v
        add  acc1, acc1, tmp0
.endm

/* basemul_pair :
 *
 * Computes the output pair i (coefficients 2i, 2i+1) of r and advances all
 * pointers to pair i+1.
 */
.macro basemul_pair
        li   acc0, 0
        li   acc1, 0
        basemul_acc 0
        basemul_acc 1
#if MLK_RV32IM_INTERNAL_BASEMUL_K >= 3
        basemul_acc 2
#endif
#if MLK_RV32IM_INTERNAL_BASEMUL_K >= 4
        basemul_acc 3
#endif
        /* Bounds: |acc0|, |acc1| < 2^30. */

        barrett tmp1, acc0, f, f_w, tmp0
        sh   tmp1, 0(r_ptr)
        barrett tmp1, acc1, f, f_w, tmp0
        sh   tmp1, 2(r_ptr)

        addi a_ptr, a_ptr, 4
        addi b_ptr, b_ptr, 4
        addi c_ptr, c_ptr, 2
        addi r_ptr, r_ptr, 4
.endm

/* Save/restore the ILP32 ABI callee-saved registers s0..s1 used below. The
 * 16-byte frame preserves the required 16-byte stack alignment. */
.macro save_regs
        addi sp, sp, -16
        sw   s0,  0(sp)
        sw   s1,  4(sp)
.endm

.macro restore_regs
        lw   s0,  0(sp)
        lw   s1,  4(sp)
        addi sp, sp, 16
.endm

/*****************************************************************
 * Function
 *
 * The entry label lives in the wrapper .S file (next to its .global), so it
 * is the first thing in .text.
 *****************************************************************/

        save_regs

        /* check-magic: 3329 == MLKEM_Q */
        /* q = 3329 = 0xD01, for the multiply in mul_q_sub. */
        li   q, 3329

        /* check-magic: 169 == pow(2, -16, MLKEM_Q) */
        li   f,   169
        /* check-magic: 218038292 == round(169 * 2**32 / MLKEM_Q) */
        li   f_w, 218038292

        addi r_end, r_ptr, 512            /* 256 * 2 B */

/* The loop label names the vector length, so that the kernels for
 * all three lengths can share one assembly translation unit, as in
 * the monolithic build. */
#if MLK_RV32IM_INTERNAL_BASEMUL_K == 2
mlk_polyvec_basemul_acc_montgomery_cached_rv32im_k2_loop:
        basemul_pair
        bne  r_ptr, r_end, mlk_polyvec_basemul_acc_montgomery_cached_rv32im_k2_loop
#elif MLK_RV32IM_INTERNAL_BASEMUL_K == 3
mlk_polyvec_basemul_acc_montgomery_cached_rv32im_k3_loop:
        basemul_pair
        bne  r_ptr, r_end, mlk_polyvec_basemul_acc_montgomery_cached_rv32im_k3_loop
#elif MLK_RV32IM_INTERNAL_BASEMUL_K == 4
mlk_polyvec_basemul_acc_montgomery_cached_rv32im_k4_loop:
        basemul_pair
        bne  r_ptr, r_end, mlk_polyvec_basemul_acc_montgomery_cached_rv32im_k4_loop
#else
#error "MLK_RV32IM_INTERNAL_BASEMUL_K must be 2, 3, or 4"
#endif

        restore_regs
        ret

/* To facilitate single-compilation-unit (SCU) builds, undefine all macros. */
#undef r_ptr
#undef a_ptr
#undef b_ptr
#undef c_ptr
#undef r_end
#undef acc0
#undef acc1
#undef a0v
#undef a1v
#undef b0v
#undef b1v
#undef cv
#undef tmp0
#undef tmp1
#undef f
#undef f_w
#undef q
