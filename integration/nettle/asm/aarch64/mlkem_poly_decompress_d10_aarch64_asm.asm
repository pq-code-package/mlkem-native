C dev/aarch64_opt/src/mlkem_poly_decompress_d10_aarch64_asm.S
C
C Copyright (c) The mlkem-native project authors
C SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
C
C WARNING: This file is auto-derived from the mlkem-native source file
C   dev/aarch64_opt/src/mlkem_poly_decompress_d10_aarch64_asm.S using scripts/simpasm. Do not modify it directly.
C

        .text
        ALIGN(4)
PROLOGUE(_nettle_mlkem_native_poly_decompress_d10_aarch64_asm)
        .cfi_startproc
        ld1 { v16.16b, v17.16b, v18.16b, v19.16b }, [x2], #64
        ld1 { v20.16b }, [x2]
        mov x3, #0x8                // =8

Lmlk_poly_decompress_d10_loop_start:
        add x4, x1, #0xa
        add x5, x1, #0x14
        add x6, x1, #0x18
        ld1 { v0.16b }, [x1]
        ld1 { v1.16b }, [x4]
        ld1 { v2.16b }, [x5]
        ld1 { v3.16b }, [x6]
        add x1, x1, #0x28
        tbl v4.16b, { v0.16b }, v16.16b
        ushl v4.8h, v4.8h, v18.8h
        and v4.16b, v4.16b, v19.16b
        tbl v5.16b, { v1.16b }, v16.16b
        ushl v5.8h, v5.8h, v18.8h
        and v5.16b, v5.16b, v19.16b
        tbl v6.16b, { v2.16b }, v16.16b
        ushl v6.8h, v6.8h, v18.8h
        and v6.16b, v6.16b, v19.16b
        tbl v7.16b, { v3.16b }, v17.16b
        ushl v7.8h, v7.8h, v18.8h
        and v7.16b, v7.16b, v19.16b
        sqrdmulh v4.8h, v4.8h, v20.8h
        sqrdmulh v5.8h, v5.8h, v20.8h
        sqrdmulh v6.8h, v6.8h, v20.8h
        sqrdmulh v7.8h, v7.8h, v20.8h
        stp q4, q5, [x0], #0x40
        stp q6, q7, [x0, #-0x20]
        subs x3, x3, #0x1
        cbnz x3, Lmlk_poly_decompress_d10_loop_start
        ret
        .cfi_endproc

EPILOGUE(_nettle_mlkem_native_poly_decompress_d10_aarch64_asm)
