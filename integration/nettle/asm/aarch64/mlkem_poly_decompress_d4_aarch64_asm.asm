C dev/aarch64_opt/src/mlkem_poly_decompress_d4_aarch64_asm.S
C
C Copyright (c) The mlkem-native project authors
C SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
C
C WARNING: This file is auto-derived from the mlkem-native source file
C   dev/aarch64_opt/src/mlkem_poly_decompress_d4_aarch64_asm.S using scripts/simpasm. Do not modify it directly.
C

        .text
        ALIGN(4)
PROLOGUE(_nettle_mlkem_native_poly_decompress_d4_aarch64_asm)
        .cfi_startproc
        ld1 { v17.16b, v18.16b }, [x2]
        movi v19.16b, #0xf
        mov x3, #0x8                // =8

Lmlk_poly_decompress_d4_loop_start:
        ld1 { v0.16b }, [x1], #16
        and v1.16b, v0.16b, v19.16b
        ushr v2.16b, v0.16b, #0x4
        zip1 v3.16b, v1.16b, v2.16b
        zip2 v16.16b, v1.16b, v2.16b
        tbl v4.16b, { v17.16b }, v3.16b
        tbl v5.16b, { v18.16b }, v3.16b
        tbl v6.16b, { v17.16b }, v16.16b
        tbl v7.16b, { v18.16b }, v16.16b
        st2 { v4.16b, v5.16b }, [x0], #32
        st2 { v6.16b, v7.16b }, [x0], #32
        subs x3, x3, #0x1
        cbnz x3, Lmlk_poly_decompress_d4_loop_start
        ret
        .cfi_endproc

EPILOGUE(_nettle_mlkem_native_poly_decompress_d4_aarch64_asm)
