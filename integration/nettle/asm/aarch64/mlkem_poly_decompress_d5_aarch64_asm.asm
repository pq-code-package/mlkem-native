C dev/aarch64_opt/src/mlkem_poly_decompress_d5_aarch64_asm.S
C
C Copyright (c) The mlkem-native project authors
C SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
C
C WARNING: This file is auto-derived from the mlkem-native source file
C   dev/aarch64_opt/src/mlkem_poly_decompress_d5_aarch64_asm.S using scripts/simpasm. Do not modify it directly.
C

        .text
        ALIGN(4)
PROLOGUE(_nettle_mlkem_native_poly_decompress_d5_aarch64_asm)
        .cfi_startproc
        ld1 { v16.16b, v17.16b, v18.16b, v19.16b }, [x2], #64
        ld1 { v20.16b, v21.16b }, [x2], #32
        ld1 { v22.16b }, [x2]
        mov x3, #0x8                // =8

Lmlk_poly_decompress_d5_loop_start:
        add x4, x1, #0x4
        ld1 { v0.16b }, [x1]
        ld1 { v1.16b }, [x4]
        add x1, x1, #0x14
        tbl v2.16b, { v0.16b }, v16.16b
        ushl v2.8h, v2.8h, v20.8h
        and v2.16b, v2.16b, v21.16b
        tbl v3.16b, { v0.16b }, v17.16b
        ushl v3.8h, v3.8h, v20.8h
        and v3.16b, v3.16b, v21.16b
        tbl v4.16b, { v0.16b }, v18.16b
        ushl v4.8h, v4.8h, v20.8h
        and v4.16b, v4.16b, v21.16b
        tbl v5.16b, { v1.16b }, v19.16b
        ushl v5.8h, v5.8h, v20.8h
        and v5.16b, v5.16b, v21.16b
        sqrdmulh v2.8h, v2.8h, v22.8h
        sqrdmulh v3.8h, v3.8h, v22.8h
        sqrdmulh v4.8h, v4.8h, v22.8h
        sqrdmulh v5.8h, v5.8h, v22.8h
        stp q2, q3, [x0], #0x40
        stp q4, q5, [x0, #-0x20]
        subs x3, x3, #0x1
        cbnz x3, Lmlk_poly_decompress_d5_loop_start
        ret
        .cfi_endproc

EPILOGUE(_nettle_mlkem_native_poly_decompress_d5_aarch64_asm)
