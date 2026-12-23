/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/*
 * Keccak-f[1600] rounds for keccak_f1600_x1_avx512_asm (one state, in
 * xmm registers) and keccak_f1600_x4_avx512_asm (four states, in ymm
 * registers).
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
 * The macros take the register class V (xmm or ymm), and some also the
 * number n of quadwords in it (2 or 4). x86 assemblers have no register
 * aliases (.req), so registers are passed as numbers: with V = xmm and
 * a0 = 5, %\V\a0 is %xmm5, and %\V\()30 is %xmm30.
 *
 * Register allocation: every lane of the state has a register of its
 * own, with state j in quadword j, and there are no spills.
 *
 *   V0..V24    the 25 lanes; lane x+5y is A[x,y] in FIPS 202
 *   V25..V29   theta: C[x], the parity of column x, in V(25+x), then
 *              D[x+1] in its place for x < 4
 *   V29        chi: copy of A[0,y]
 *   V30        theta: D[0]; restore: temporary
 *   V31        theta: temporary; chi: copy of A[1,y]
 *
 * pi by register renaming: pi sets A[x,y] = A[x+3y,x] (indices mod 5),
 * that is, lane i of the new state is lane sigma(i) of the old one, where
 *
 *   sigma = (0, 6, 12, 18, 24,  3,  9, 10, 16, 22,  1,  7, 13, 19, 20,
 *            4, 5, 11, 17, 23,  2,  8, 14, 15, 21)
 *
 * keccak_round moves no data for pi. It takes the numbers a0..a24 of
 * the registers that hold lanes 0..24, and chi works on row y of the
 * new state in registers a<sigma(5y)> to a<sigma(5y+4)>. Lane i of the
 * result is then in register a<sigma(i)>, and the next round is called
 * with that list.
 *
 * Order of a round: keccak_round computes D for all columns, and then
 * completes the rows of the new state one after the other, each with
 * theta, rho and chi on its five lanes. These lanes come from the five
 * columns of the old state, so with theta and rho column by column,
 * most of chi would have to wait for the last column. This is for speed
 * only; it was measured on AMD Zen 4.
 *
 * theta could also add C[x-1] and rol(C[x+1], 1) to a lane with one
 * vpternlogq, which saves the five XORs that form D. But the rows need
 * all columns at the same time: ten registers for these values instead
 * of five for D, and only seven are free.
 *
 * Four rounds per loop iteration: keccak_f1600_4rounds calls
 * keccak_round with the identity, sigma, sigma^2 and sigma^3 as the
 * list, and then moves lane i back to register i for the next
 * iteration (the restore). sigma is one cycle of length 24 on lanes
 * 1..24, so only all 24 rounds unrolled would need no restore.
 */

/* C = A0 ^ A1 ^ A2 ^ A3 ^ A4, for one column */
.macro xor5 V, c, a0, a1, a2, a3, a4
        vmovdqa64  %\V\a0, %\V\c
        vpternlogq $0x96, %\V\a2, %\V\a1, %\V\c
        vpternlogq $0x96, %\V\a4, %\V\a3, %\V\c
.endm

/* D[x] = C[x-1] ^ rol(C[x+1], 1); V31 is a temporary */
.macro theta_d V, d, cprev, cnext
        vprolq     $1, %\V\cnext, %\V\()31
        vpxorq     %\V\()31, %\V\cprev, %\V\d
.endm

/* theta on the five lanes of one row: A ^= D of the column of the lane */
.macro theta_row V, d0, d1, d2, d3, d4, a0, a1, a2, a3, a4
        vpxorq     %\V\d0, %\V\a0, %\V\a0
        vpxorq     %\V\d1, %\V\a1, %\V\a1
        vpxorq     %\V\d2, %\V\a2, %\V\a2
        vpxorq     %\V\d3, %\V\a3, %\V\a3
        vpxorq     %\V\d4, %\V\a4, %\V\a4
.endm

/* rho on the five lanes of one row; A[0,0] is not rotated (r0 = 0) */
.macro rho_row V, r0, r1, r2, r3, r4, a0, a1, a2, a3, a4
.if \r0 != 0
        vprolq     $\r0, %\V\a0, %\V\a0
.endif
        vprolq     $\r1, %\V\a1, %\V\a1
        vprolq     $\r2, %\V\a2, %\V\a2
        vprolq     $\r3, %\V\a3, %\V\a3
        vprolq     $\r4, %\V\a4, %\V\a4
.endm

/*
 * chi on one row: A[x] ^= ~A[x+1] & A[x+2] (0xd2), with the first two
 * lanes saved in V29 and V31 for the last two. If rc is not `none`, also
 * iota: A[0] ^= the round constant at rc(%rsi), broadcast to n quadwords.
 */
.macro chi_row V, n, rc, a0, a1, a2, a3, a4
        vmovdqa64  %\V\a0, %\V\()29
        vmovdqa64  %\V\a1, %\V\()31
        vpternlogq $0xd2, %\V\a2, %\V\a1, %\V\a0
.ifnc \rc, none
        vpxorq     \rc(%rsi){1to\n}, %\V\a0, %\V\a0
.endif
        vpternlogq $0xd2, %\V\a3, %\V\a2, %\V\a1
        vpternlogq $0xd2, %\V\a4, %\V\a3, %\V\a2
        vpternlogq $0xd2, %\V\()29, %\V\a4, %\V\a3
        vpternlogq $0xd2, %\V\()31, %\V\()29, %\V\a4
.endm

/*
 * One round, with lane i in register \a<i> and the round constant at
 * rc(%rsi). Lane i of the result is in register \a<sigma(i)>.
 */
.macro keccak_round V, n, rc, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24
        /*
         * C and D of theta. D[x] replaces C[x-1], which D[x-2] needs as
         * well: hence the order 0, 2, 4, 1, 3, and D[0] in V30.
         */
        xor5       \V, 25, \a0, \a5, \a10, \a15, \a20
        xor5       \V, 26, \a1, \a6, \a11, \a16, \a21
        xor5       \V, 27, \a2, \a7, \a12, \a17, \a22
        xor5       \V, 28, \a3, \a8, \a13, \a18, \a23
        xor5       \V, 29, \a4, \a9, \a14, \a19, \a24
        theta_d    \V, 30, 29, 26
        theta_d    \V, 26, 26, 28
        theta_d    \V, 28, 28, 25
        theta_d    \V, 25, 25, 27
        theta_d    \V, 27, 27, 29
        /* Row by row of the result: theta, rho, pi by renaming, chi; iota */
        theta_row  \V, 30, 25, 26, 27, 28, \a0, \a6, \a12, \a18, \a24
        rho_row    \V, 0, 44, 43, 21, 14, \a0, \a6, \a12, \a18, \a24
        chi_row    \V, \n, \rc, \a0, \a6, \a12, \a18, \a24
        theta_row  \V, 27, 28, 30, 25, 26, \a3, \a9, \a10, \a16, \a22
        rho_row    \V, 28, 20, 3, 45, 61, \a3, \a9, \a10, \a16, \a22
        chi_row    \V, \n, none, \a3, \a9, \a10, \a16, \a22
        theta_row  \V, 25, 26, 27, 28, 30, \a1, \a7, \a13, \a19, \a20
        rho_row    \V, 1, 6, 25, 8, 18, \a1, \a7, \a13, \a19, \a20
        chi_row    \V, \n, none, \a1, \a7, \a13, \a19, \a20
        theta_row  \V, 28, 30, 25, 26, 27, \a4, \a5, \a11, \a17, \a23
        rho_row    \V, 27, 36, 10, 15, 56, \a4, \a5, \a11, \a17, \a23
        chi_row    \V, \n, none, \a4, \a5, \a11, \a17, \a23
        theta_row  \V, 26, 27, 28, 30, 25, \a2, \a8, \a14, \a15, \a21
        rho_row    \V, 62, 55, 39, 41, 2, \a2, \a8, \a14, \a15, \a21
        chi_row    \V, \n, none, \a2, \a8, \a14, \a15, \a21
.endm

/*
 * V\d = V\s, for the restore. If both registers are below 16, this is
 * the VEX vmovdqa, otherwise the EVEX vmovdqa64. GNU as -O2 assembles
 * vmovdqa64 of registers below 16 as vmovdqa, while GNU as without -O2
 * and LLVM keep it; writing vmovdqa gives the same code with all of
 * them. GNU as and LLVM also agree on the encoding of vmovdqa itself:
 * from one of V8..V15 to one of V0..V7, both choose the store form
 * (opcode 7F), which has the 2-byte VEX prefix.
 */
.macro vmov V, s, d
.if \s < 16 && \d < 16
        vmovdqa    %\V\s, %\V\d
.else
        vmovdqa64  %\V\s, %\V\d
.endif
.endm

/*
 * Lane r0 is in register r1, lane r1 in r2, ..., lane r5 in r0: move
 * each of them to its own register, with V30 as the temporary.
 */
.macro cycle6 V, r0, r1, r2, r3, r4, r5
        vmov       \V, \r0, 30
        vmov       \V, \r1, \r0
        vmov       \V, \r2, \r1
        vmov       \V, \r3, \r2
        vmov       \V, \r4, \r3
        vmov       \V, \r5, \r4
        vmov       \V, 30, \r5
.endm

/*
 * Four rounds, with the round constants at 0(%rsi) to 24(%rsi). Lane i
 * is in register i before and after.
 */
.macro keccak_f1600_4rounds V, n
        keccak_round \V, \n, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24
        keccak_round \V, \n, 8, 0, 6, 12, 18, 24, 3, 9, 10, 16, 22, 1, 7, 13, 19, 20, 4, 5, 11, 17, 23, 2, 8, 14, 15, 21
        keccak_round \V, \n, 16, 0, 9, 13, 17, 21, 18, 22, 1, 5, 14, 6, 10, 19, 23, 2, 24, 3, 7, 11, 15, 12, 16, 20, 4, 8
        keccak_round \V, \n, 24, 0, 22, 19, 11, 8, 17, 14, 6, 3, 20, 9, 1, 23, 15, 12, 21, 18, 10, 7, 4, 13, 5, 2, 24, 16
        /*
         * Lane i is now in register sigma^4(i). sigma^4 keeps lane 0 in
         * place and moves the others in four cycles of length 6.
         */
        cycle6     \V, 1, 14, 13, 4, 16, 17
        cycle6     \V, 2, 23, 21, 3, 7, 9
        cycle6     \V, 5, 11, 6, 20, 19, 24
        cycle6     \V, 8, 18, 10, 22, 12, 15
.endm
