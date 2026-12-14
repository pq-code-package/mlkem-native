C dev/aarch64_opt/src/mlkem_poly_mulcache_compute_aarch64_asm.S
C
C Copyright (c) The mlkem-native project authors
C SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
C
C WARNING: This file is auto-derived from the mlkem-native source file
C   dev/aarch64_opt/src/mlkem_poly_mulcache_compute_aarch64_asm.S using scripts/simpasm. Do not modify it directly.
C

        .text
        ALIGN(4)
PROLOGUE(_nettle_mlkem_native_poly_mulcache_compute_aarch64_asm)
        .cfi_startproc
        mov w5, #0xd01              // =3329
        dup v6.8h, w5
        mov w5, #0x4ebf             // =20159
        dup v7.8h, w5
        mov x4, #0x10               // =16
        ldr q0, [x1], #0x20
        ldur q2, [x1, #-0x10]
        ldr q19, [x1], #0x20
        ldr q29, [x3], #0x10
        ldur q16, [x1, #-0x10]
        ldr q18, [x2], #0x10
        ldr q26, [x1], #0x20
        ldr q25, [x2], #0x10
        uzp2 v5.8h, v0.8h, v2.8h
        ldr q28, [x3], #0x10
        ldur q7, [x1, #-0x10]
        ldr q2, [x1], #0x20
        uzp2 v27.8h, v19.8h, v16.8h
        sqrdmulh v16.8h, v5.8h, v29.8h
        ldr q17, [x3], #0x10
        ldr q19, [x3], #0x10
        mul v5.8h, v5.8h, v18.8h
        uzp2 v29.8h, v26.8h, v7.8h
        mul v26.8h, v27.8h, v25.8h
        sqrdmulh v4.8h, v27.8h, v28.8h
        mls v5.8h, v16.8h, v6.h[0]
        lsr x4, x4, #1
        sub x4, x4, #0x2

Lmlk_poly_mulcache_compute_loop_start:
        str q5, [x0], #0x10
        sqrdmulh v22.8h, v29.8h, v17.8h
        ldr q28, [x2], #0x10
        ldur q24, [x1, #-0x10]
        ldr q0, [x1], #0x20
        mls v26.8h, v4.8h, v6.h[0]
        ldur q16, [x1, #-0x10]
        ldr q17, [x3], #0x10
        mul v5.8h, v29.8h, v28.8h
        uzp2 v23.8h, v2.8h, v24.8h
        ldr q18, [x2], #0x10
        mls v5.8h, v22.8h, v6.h[0]
        uzp2 v29.8h, v0.8h, v16.8h
        sqrdmulh v4.8h, v23.8h, v19.8h
        ldr q2, [x1], #0x20
        ldr q19, [x3], #0x10
        str q26, [x0], #0x10
        mul v26.8h, v23.8h, v18.8h
        subs x4, x4, #0x1
        cbnz x4, Lmlk_poly_mulcache_compute_loop_start
        mls v26.8h, v4.8h, v6.h[0]
        str q5, [x0], #0x10
        ldr q5, [x2], #0x10
        ldur q4, [x1, #-0x10]
        sqrdmulh v16.8h, v29.8h, v17.8h
        ldr q0, [x2], #0x10
        mul v29.8h, v29.8h, v5.8h
        uzp2 v18.8h, v2.8h, v4.8h
        str q26, [x0], #0x10
        sqrdmulh v17.8h, v18.8h, v19.8h
        mls v29.8h, v16.8h, v6.h[0]
        mul v26.8h, v18.8h, v0.8h
        mls v26.8h, v17.8h, v6.h[0]
        str q29, [x0], #0x10
        str q26, [x0], #0x10
        ret
        .cfi_endproc

EPILOGUE(_nettle_mlkem_native_poly_mulcache_compute_aarch64_asm)
