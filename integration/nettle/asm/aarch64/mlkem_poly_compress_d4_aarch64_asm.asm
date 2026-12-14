C dev/aarch64_opt/src/mlkem_poly_compress_d4_aarch64_asm.S
C
C Copyright (c) The mlkem-native project authors
C SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
C
C WARNING: This file is auto-derived from the mlkem-native source file
C   dev/aarch64_opt/src/mlkem_poly_compress_d4_aarch64_asm.S using scripts/simpasm. Do not modify it directly.
C

        .text
        ALIGN(4)
PROLOGUE(_nettle_mlkem_native_poly_compress_d4_aarch64_asm)
        .cfi_startproc
        mov w3, #0x9d8              // =2520
        dup v24.8h, w3
        movi v25.16b, #0x8
        mov x2, #0x4                // =4

Lmlk_poly_compress_d4_loop_start:
        ldp q0, q1, [x1], #0x80
        ldp q2, q3, [x1, #-0x60]
        ldp q4, q5, [x1, #-0x40]
        ldp q6, q7, [x1, #-0x20]
        sqdmulh v0.8h, v0.8h, v24.8h
        sqdmulh v1.8h, v1.8h, v24.8h
        sqdmulh v2.8h, v2.8h, v24.8h
        sqdmulh v3.8h, v3.8h, v24.8h
        sqdmulh v4.8h, v4.8h, v24.8h
        sqdmulh v5.8h, v5.8h, v24.8h
        sqdmulh v6.8h, v6.8h, v24.8h
        sqdmulh v7.8h, v7.8h, v24.8h
        uzp1 v16.16b, v0.16b, v1.16b
        uzp1 v17.16b, v2.16b, v3.16b
        uzp1 v20.16b, v16.16b, v17.16b
        uzp2 v21.16b, v16.16b, v17.16b
        uzp1 v18.16b, v4.16b, v5.16b
        uzp1 v19.16b, v6.16b, v7.16b
        uzp1 v22.16b, v18.16b, v19.16b
        uzp2 v23.16b, v18.16b, v19.16b
        add v20.16b, v20.16b, v25.16b
        add v21.16b, v21.16b, v25.16b
        sri v21.16b, v20.16b, #0x4
        add v22.16b, v22.16b, v25.16b
        add v23.16b, v23.16b, v25.16b
        sri v23.16b, v22.16b, #0x4
        st1 { v21.16b }, [x0], #16
        st1 { v23.16b }, [x0], #16
        subs x2, x2, #0x1
        cbnz x2, Lmlk_poly_compress_d4_loop_start
        ret
        .cfi_endproc

EPILOGUE(_nettle_mlkem_native_poly_compress_d4_aarch64_asm)
