C dev/aarch64_opt/src/mlkem_poly_decompress_d11_aarch64_asm.S
C
C Copyright (c) The mlkem-native project authors
C SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
C
C WARNING: This file is auto-derived from the mlkem-native source file
C   dev/aarch64_opt/src/mlkem_poly_decompress_d11_aarch64_asm.S using scripts/simpasm. Do not modify it directly.
C

        .text
        ALIGN(4)
PROLOGUE(_nettle_mlkem_native_poly_decompress_d11_aarch64_asm)
        .cfi_startproc
        ld1 { v24.16b, v25.16b, v26.16b, v27.16b }, [x2], #64
        ld1 { v28.16b, v29.16b }, [x2], #32
        ld1 { v30.16b }, [x2]
        mov x3, #0x8                // =8

Lmlk_poly_decompress_d11_loop_start:
        add x4, x1, #0xb
        add x5, x1, #0x16
        add x6, x1, #0x1c
        ld1 { v0.16b }, [x1]
        ld1 { v1.16b }, [x4]
        ld1 { v2.16b }, [x5]
        ld1 { v3.16b }, [x6]
        add x1, x1, #0x2c
        tbl v4.16b, { v0.16b }, v24.16b
        tbl v16.16b, { v0.16b }, v25.16b
        ushl v4.8h, v4.8h, v28.8h
        sli v4.8h, v16.8h, #0xc
        and v4.16b, v4.16b, v29.16b
        tbl v5.16b, { v1.16b }, v24.16b
        tbl v17.16b, { v1.16b }, v25.16b
        ushl v5.8h, v5.8h, v28.8h
        sli v5.8h, v17.8h, #0xc
        and v5.16b, v5.16b, v29.16b
        tbl v6.16b, { v2.16b }, v24.16b
        tbl v18.16b, { v2.16b }, v25.16b
        ushl v6.8h, v6.8h, v28.8h
        sli v6.8h, v18.8h, #0xc
        and v6.16b, v6.16b, v29.16b
        tbl v7.16b, { v3.16b }, v26.16b
        tbl v19.16b, { v3.16b }, v27.16b
        ushl v7.8h, v7.8h, v28.8h
        sli v7.8h, v19.8h, #0xc
        and v7.16b, v7.16b, v29.16b
        sqrdmulh v4.8h, v4.8h, v30.8h
        sqrdmulh v5.8h, v5.8h, v30.8h
        sqrdmulh v6.8h, v6.8h, v30.8h
        sqrdmulh v7.8h, v7.8h, v30.8h
        stp q4, q5, [x0], #0x40
        stp q6, q7, [x0, #-0x20]
        subs x3, x3, #0x1
        cbnz x3, Lmlk_poly_decompress_d11_loop_start
        ret
        .cfi_endproc

EPILOGUE(_nettle_mlkem_native_poly_decompress_d11_aarch64_asm)
