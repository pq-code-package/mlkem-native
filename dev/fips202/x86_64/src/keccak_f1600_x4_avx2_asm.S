/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */
#include "../../../../common.h"

#if defined(MLK_SYS_X86_64_AVX2) && \
    defined(MLK_FIPS202_X86_64_NEED_X4_AVX2) && \
    !defined(MLK_CONFIG_MULTILEVEL_NO_SHARED)
/*yaml
  Name: keccak_f1600_x4_avx2_asm
  Description: x86_64 AVX2 Keccak-f[1600] permutation for four sequential states
  Signature: void mlk_keccak_f1600_x4_avx2_asm(uint64_t states[100], const uint64_t rc[24], const uint64_t rho8[4], const uint64_t rho56[4])
  ABI:
    Architecture: x86_64
    CallingConvention: SysV
    Features: [AVX2]
    rdi:
      type: buffer
      size_bytes: 800
      permissions: read/write
      c_parameter: uint64_t states[100]
      description: Four sequential Keccak states (4 x 25 x uint64_t)
    rsi:
      type: buffer
      size_bytes: 192
      permissions: read-only
      c_parameter: const uint64_t rc[24]
      description: Round constants (24 x uint64_t)
    rdx:
      type: buffer
      size_bytes: 32
      permissions: read-only
      c_parameter: const uint64_t rho8[4]
      description: Rotation constant rho8 (4 x uint64_t)
    rcx:
      type: buffer
      size_bytes: 32
      permissions: read-only
      c_parameter: const uint64_t rho56[4]
      description: Rotation constant rho56 (4 x uint64_t)
*/

/* simpasm: header-end */

/*
 * Algorithm
 * =========
 *
 * Keccak-f1600 permutes 25 lanes A[x,y] of 64 bits. All coordinates are
 * mod 5, and row y consists of the lanes A[0,y], ..., A[4,y].
 *
 *   for each of the 24 rounds, with round constant RC:
 *     for each x:
 *       C[x] = A[x,0] ^ A[x,1] ^ A[x,2] ^ A[x,3] ^ A[x,4]    theta: parities
 *     for each x:
 *       D[x] = C[x-1] ^ rol(C[x+1], 1)
 *     for each new row y:
 *       for each x, with (u,v) = (x+3y, x):              pi: (u,v) -> (x,y)
 *         B[x] = A[u,v] ^ D[u]                           theta: add parities
 *         B[x] = rol(B[x], r[u,v])                       rho
 *       for each x:
 *         A'[x,y] = B[x] ^ (~B[x+1] & B[x+2])            chi
 *     A'[0,0] ^= RC                                      iota
 *     A = A'
 *
 * r[u,v] are the rotation amounts of rho. Note that B[x] comes from old row
 * x: Each new row is computed from one lane of each old row.
 *
 * Data layout
 * ===========
 *
 * There are four states. Lane i = x+5y of state j is quadword j of a ymm
 * register or of a 32-byte stack slot. Slot k is at 32k(%rsp), k < 24.
 *
 * At the start of a round, lanes 0..19 (rows 0..3) are in the stack, and
 *
 *   A20..A24   ymm0..ymm4     lanes 20..24 (row 4)
 *   R0..R4     ymm5..ymm9     Rx is the parity of column x in rows 0..3
 *
 * During a round, also
 *
 *   D0..D4     ymm10..ymm14   D[x]
 *   T          ymm15          temporary
 *
 * Macros take registers as numbers.
 *
 * pi without copies
 * =================
 *
 * Each of the new rows 0..3 is computed from four lanes in stack slots and
 * one lane of row 4 in a register. The four slots are free once they are
 * read. Four lanes of the new row overwrite them, and the fifth goes to a
 * spare slot. The new row 4 stays in registers, so the four slots that it is
 * computed from are the spare ones in the next round.
 *
 * We are free to choose which lane of a new row goes to which of its five
 * slots, and do it such that the layout repeats after two rounds: In even
 * rounds, lane i is read from slot i and written to slot tau(i), and in odd
 * rounds it is read from slot tau(i) and written to slot i, where
 *
 *   tau = ( 0, 12, 20,  6, 18,
 *          16,  3, 10, 21,  9,
 *           7, 19,  1, 13, 22,
 *          23,  5, 17,  4, 11)
 *
 * The spare slots are 20, 21, 22, 23 in even and 2, 8, 14, 15 in odd rounds.
 *
 * tau is derived as follows: As each new row takes one lane from each old
 * row, a lane is determined by its old row and the new row it is used for.
 * For lane (x,y), these are y and 2x+3y. Swapping the two gives the map
 *
 *   (x,y) -> (2x+y, 2x+3y)
 *
 * It sends the lanes of new row y to those that this row is computed from,
 * as required. It is its own inverse, so a second round restores the layout.
 * tau is this map, except where it leads to row 4, which has no slots: Lanes
 * 2, 8, 14, 15 go to the spare slots instead.
 *
 * Order of instructions
 * =====================
 *
 * rho is mostly shifts, chi has none, and shifts have fewer execution ports
 * than logic operations. Hence, theta and rho for one row alternate with chi
 * for the row before.
 *
 * The parities R0..R4 for the next round are computed along with chi for
 * row 3, when the new rows 0..2 are in the stack already.
 */
#define A20 0
#define A21 1
#define A22 2
#define A23 3
#define A24 4
#define R0 5
#define R1 6
#define R2 7
#define R3 8
#define R4 9
#define D0 10
#define D1 11
#define D2 12
#define D3 13
#define D4 14
#define T 15

/* Lanes 0..19 to stack slots, in even and in odd rounds */
#define IDENTITY 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19
#define TAU 0,12,20,6,18,16,3,10,21,9,7,19,1,13,22,23,5,17,4,11

/*
 * Order of operands: Where a commutative instruction (vpxor, vpor) has one
 * source register in ymm8-15 and the other in ymm0-7, the one in ymm8-15
 * comes second. Only then do all assemblers emit the same bytes: clang's
 * assembler would swap the operands itself to use the 2-byte VEX prefix,
 * while GNU as keeps the order. The HOL Light proofs are about these bytes.
 * Where the registers are macro parameters, .if chooses.
 */
.macro xor2 a, r /* r ^= a */
.if \a >= 8 && \r < 8 /* see the note on operand order */
        vpxor      %ymm\r, %ymm\a, %ymm\r
.else
        vpxor      %ymm\a, %ymm\r, %ymm\r
.endif
.endm

/* r = rol(r, n) */
.macro rol64 r, n
.if \n == 8
        vpshufb    (%rdx), %ymm\r, %ymm\r
.elseif \n == 56
        vpshufb    (%rcx), %ymm\r, %ymm\r
.elseif \n == 1
        vpsrlq     $63, %ymm\r, %ymm15
        vpaddq     %ymm\r, %ymm\r, %ymm\r
        vpor       %ymm\r, %ymm15, %ymm\r
.elseif \n != 0
        vpsrlq     $(64-\n), %ymm\r, %ymm15
        vpsllq     $\n, %ymm\r, %ymm\r
        vpor       %ymm\r, %ymm15, %ymm\r
.endif
.endm

/* theta: D[x] = C[x-1] ^ rol(C[x+1], 1) */
.macro theta_d d, cprev, cnext
        vpsrlq     $63, %ymm\cnext, %ymm15
        vpaddq     %ymm\cnext, %ymm\cnext, %ymm\d
        vpor       %ymm15, %ymm\d, %ymm\d
        xor2       \cprev, \d
.endm

/* theta and rho for the lane in a slot: r = rol(lane ^ D[x], n) */
.macro lane r, slot, d, n
        vpxor      32*\slot(%rsp), %ymm\d, %ymm\r
        rol64      \r, \n
.endm

/* theta and rho for a lane of row 4, in place */
.macro lane4 r, d, n
        xor2       \d, \r
        rol64      \r, \n
.endm

/* chi: r = a ^ (~b & c) */
.macro chi r, a, b, c
        vpandn     %ymm\c, %ymm\b, %ymm\r
        xor2       \a, \r
.endm

/* chi to a slot */
.macro chi_st slot, a, b, c
        chi        T, \a, \b, \c
        vmovdqu    %ymm15, 32*\slot(%rsp)
.endm

/* chi and iota to a slot; the round constant is at rc(%rsi). Overwrites a. */
.macro chi_iota_st slot, rc, a, b, c
        chi        T, \a, \b, \c
        vpbroadcastq \rc(%rsi), %ymm\a
        xor2       \a, T
        vmovdqu    %ymm15, 32*\slot(%rsp)
.endm

/*
 * chi to a slot and to r, then r ^= the lanes above it in its column, from
 * slots s0, s1, s2
 */
.macro chi_parity r, slot, a, b, c, s0, s1, s2
        chi        \r, \a, \b, \c
        vmovdqu    %ymm\r, 32*\slot(%rsp)
        vpxor      32*\s0(%rsp), %ymm\r, %ymm\r
        vpxor      32*\s1(%rsp), %ymm\r, %ymm\r
        vpxor      32*\s2(%rsp), %ymm\r, %ymm\r
.endm

/*
 * One round. Old lane k is in slot \i<k>, new lane k goes to slot \o<k>, for
 * k < 20. The round constant is at rc(%rsi).
 */
.macro keccak_round rc, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19
        /* theta: Rx = C[x], then D[x] */
        xor2       A20, R0
        xor2       A21, R1
        xor2       A22, R2
        xor2       A23, R3
        xor2       A24, R4
        theta_d    D0, R4, R1
        theta_d    D1, R0, R2
        theta_d    D2, R1, R3
        theta_d    D3, R2, R4
        theta_d    D4, R3, R0
        /* Row 0 in R0, R1, R2, R3, A24 */
        lane       R0, \i0, D0, 0
        lane       R1, \i6, D1, 44
        lane       R2, \i12, D2, 43
        lane       R3, \i18, D3, 21
        lane4      A24, D4, 14
        /* chi for row 0; row 1 in R4, R3, A24, R0, A22 */
        lane4      A22, D2, 61
        lane       R4, \i3, D3, 28
        chi_st     \o1, R1, R2, R3
        chi_st     \o2, R2, R3, A24
        chi_st     \o3, R3, A24, R0
        lane       R3, \i9, D4, 20
        chi_st     \o4, A24, R0, R1
        lane       A24, \i10, D0, 3
        chi_iota_st \o0, \rc, R0, R1, R2
        lane       R0, \i16, D1, 45
        /* chi for row 1; row 2 in R1, R2, A24, R0, A20 */
        lane4      A20, D0, 18
        chi_st     \o5, R4, R3, A24
        lane       R1, \i1, D1, 1
        chi_st     \o6, R3, A24, R0
        lane       R2, \i7, D2, 6
        chi_st     \o7, A24, R0, A22
        lane       A24, \i13, D3, 25
        chi_st     \o8, R0, A22, R4
        lane       R0, \i19, D4, 8
        chi_st     \o9, A22, R4, R3
        /* chi for row 2; row 3 in R3, R4, A22, A24, A23 */
        lane4      A23, D3, 56
        chi_st     \o10, R1, R2, A24
        lane       R3, \i4, D4, 27
        chi_st     \o11, R2, A24, R0
        lane       R4, \i5, D0, 36
        chi_st     \o12, A24, R0, A20
        lane       A22, \i11, D1, 10
        chi_st     \o13, R0, A20, R1
        lane       A24, \i17, D2, 15
        chi_st     \o14, A20, R1, R2
        /* chi for row 3 and column parities; row 4 in D2, D3, D4, D0, A21 */
        lane       D2, \i2, D2, 62
        chi_parity R0, \o15, R3, R4, A22, \o0, \o5, \o10
        lane       D3, \i8, D3, 55
        chi_parity R1, \o16, R4, A22, A24, \o1, \o6, \o11
        lane       D4, \i14, D4, 39
        chi_parity R2, \o17, A22, A24, A23, \o2, \o7, \o12
        lane       D0, \i15, D0, 41
        chi_parity R4, \o19, A23, R3, R4, \o4, \o9, \o14
        lane4      A21, D1, 2
        chi_parity R3, \o18, A24, A23, R3, \o3, \o8, \o13
        /* chi for row 4 */
        chi        A20, D2, D3, D4
        chi        A22, D4, D0, A21
        chi        A23, D0, A21, D2
        chi        A24, A21, D2, D3
        chi        A21, D3, D4, D0
.endm

/*
 * Load lanes l and l+1 of the four states, l = off/8, from off+200j(%rdi)
 * for state j: quadword j of r<k> is lane l+k of state j.
 */
.macro load2 off, r0, r1
        vmovdqu    \off(%rdi), %xmm\r1
        vmovdqu    \off+200(%rdi), %xmm15
        vinserti128 $1, \off+400(%rdi), %ymm\r1, %ymm\r1
        vinserti128 $1, \off+600(%rdi), %ymm15, %ymm15
        vpunpcklqdq %ymm15, %ymm\r1, %ymm\r0
        vpunpckhqdq %ymm15, %ymm\r1, %ymm\r1
.endm

/* Lanes l and l+1 < 20 to their slots, and into the parities p<k> */
.macro load2_parity off, p0, p1
        load2      \off, A20, A21
        vmovdqu    %ymm0, 4*\off(%rsp)
        vmovdqu    %ymm1, 4*\off+32(%rsp)
        xor2       A20, \p0
        xor2       A21, \p1
.endm

/*
 * Store lanes l..l+3 of the four states, l = off/8, to off+200j(%rdi) for
 * state j. ymm5..ymm8 are temporaries.
 */
.macro store4 off, r0, r1, r2, r3
        vpunpcklqdq %ymm\r1, %ymm\r0, %ymm5
        vpunpckhqdq %ymm\r1, %ymm\r0, %ymm6
        vpunpcklqdq %ymm\r3, %ymm\r2, %ymm7
        vpunpckhqdq %ymm\r3, %ymm\r2, %ymm8
        vperm2i128 $0x20, %ymm7, %ymm5, %ymm\r0
        vperm2i128 $0x20, %ymm8, %ymm6, %ymm\r1
        vperm2i128 $0x31, %ymm7, %ymm5, %ymm\r2
        vperm2i128 $0x31, %ymm8, %ymm6, %ymm\r3
        vmovdqu    %ymm\r0, \off(%rdi)
        vmovdqu    %ymm\r1, \off+200(%rdi)
        vmovdqu    %ymm\r2, \off+400(%rdi)
        vmovdqu    %ymm\r3, \off+600(%rdi)
.endm

/* The same for lanes < 20, which are in their slots */
.macro store4_slots off
        vmovdqu    4*\off(%rsp), %ymm0
        vmovdqu    4*\off+32(%rsp), %ymm1
        vmovdqu    4*\off+64(%rsp), %ymm2
        vmovdqu    4*\off+96(%rsp), %ymm3
        store4     \off, 0, 1, 2, 3
.endm

.text
.balign 4
.global MLK_ASM_NAMESPACE(keccak_f1600_x4_avx2_asm)
MLK_ASM_FN_SYMBOL(keccak_f1600_x4_avx2_asm)

        movq       %rsp, %r11
        andq       $-32, %rsp
        subq       $0x300, %rsp

        /* Lanes 0..19 to slots 0..19, their column parities to R0..R4 */
        vpxor      %ymm5, %ymm5, %ymm5
        vpxor      %ymm6, %ymm6, %ymm6
        vpxor      %ymm7, %ymm7, %ymm7
        vpxor      %ymm8, %ymm8, %ymm8
        vpxor      %ymm9, %ymm9, %ymm9
        load2_parity 0, R0, R1
        load2_parity 16, R2, R3
        load2_parity 32, R4, R0
        load2_parity 48, R1, R2
        load2_parity 64, R3, R4
        load2_parity 80, R0, R1
        load2_parity 96, R2, R3
        load2_parity 112, R4, R0
        load2_parity 128, R1, R2
        load2_parity 144, R3, R4
        /* Lanes 20..24 to A20..A24 */
        load2      160, A20, A21
        load2      176, A22, A23
        vmovq      192(%rdi), %xmm4
        vmovq      592(%rdi), %xmm15
        vpinsrq    $1, 392(%rdi), %xmm4, %xmm4
        vpinsrq    $1, 792(%rdi), %xmm15, %xmm15
        vinserti128 $1, %xmm15, %ymm4, %ymm4

        /* The 24 rounds, two per iteration; r10 counts the iterations */
        mov        $0, %r10
mlk_keccak_f1600_x4_avx2:
        keccak_round 0, IDENTITY, TAU
        keccak_round 8, TAU, IDENTITY
        add        $16, %rsi
        add        $1, %r10
        cmp        $12, %r10
        jne        mlk_keccak_f1600_x4_avx2

        /* Store lanes 20..23, 24, and 0..19 */
        store4     160, A20, A21, A22, A23
        vextracti128 $1, %ymm4, %xmm5
        vmovq      %xmm4, 192(%rdi)
        vmovhpd    %xmm4, 392(%rdi)
        vmovq      %xmm5, 592(%rdi)
        vmovhpd    %xmm5, 792(%rdi)
        store4_slots 0
        store4_slots 32
        store4_slots 64
        store4_slots 96
        store4_slots 128

        /* Zeroize the stack frame */
        vpxor      %ymm0, %ymm0, %ymm0
.irp slot, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23
        vmovdqu    %ymm0, 32*\slot(%rsp)
.endr
        /* Clear upper halves of YMM registers to avoid a performance
         * penalty when switching to SSE. */
        vzeroupper
        movq       %r11, %rsp
        ret

/* To facilitate single-compilation-unit (SCU) builds, undefine all macros.
 * Don't modify by hand -- this is auto-generated by scripts/autogen. */
#undef A20
#undef A21
#undef A22
#undef A23
#undef A24
#undef R0
#undef R1
#undef R2
#undef R3
#undef R4
#undef D0
#undef D1
#undef D2
#undef D3
#undef D4
#undef T
#undef IDENTITY
#undef TAU

/* simpasm: footer-start */
#endif /* MLK_SYS_X86_64_AVX2 && MLK_FIPS202_X86_64_NEED_X4_AVX2 && \
          !MLK_CONFIG_MULTILEVEL_NO_SHARED */
