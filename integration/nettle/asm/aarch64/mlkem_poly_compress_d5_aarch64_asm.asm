C dev/aarch64_opt/src/mlkem_poly_compress_d5_aarch64_asm.S
C
C Copyright (c) The mlkem-native project authors
C SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
C
C WARNING: This file is auto-derived from the mlkem-native source file
C   dev/aarch64_opt/src/mlkem_poly_compress_d5_aarch64_asm.S using scripts/simpasm. Do not modify it directly.
C

        .text
        ALIGN(4)
PROLOGUE(_nettle_mlkem_native_poly_compress_d5_aarch64_asm)
        .cfi_startproc
        ld1 { v29.16b, v30.16b }, [x2]
        mov x3, #0x4                // =4

Lmlk_poly_compress_d5_loop_start:
        ld2 { v0.8h, v1.8h }, [x1], #32
        ld2 { v2.8h, v3.8h }, [x1], #32
        ld2 { v4.8h, v5.8h }, [x1], #32
        ld2 { v6.8h, v7.8h }, [x1], #32
        sqrdmulh v0.8h, v0.8h, v29.8h
        sqrdmulh v1.8h, v1.8h, v29.8h
        sqrdmulh v2.8h, v2.8h, v29.8h
        sqrdmulh v3.8h, v3.8h, v29.8h
        sqrdmulh v4.8h, v4.8h, v29.8h
        sqrdmulh v5.8h, v5.8h, v29.8h
        sqrdmulh v6.8h, v6.8h, v29.8h
        sqrdmulh v7.8h, v7.8h, v29.8h
        sli v0.8h, v1.8h, #0x5
        trn2 v16.8h, v0.8h, v0.8h
        sli v0.4s, v16.4s, #0xa
        trn2 v16.4s, v0.4s, v0.4s
        sli v0.2d, v16.2d, #0x14
        sli v2.8h, v3.8h, #0x5
        trn2 v17.8h, v2.8h, v2.8h
        sli v2.4s, v17.4s, #0xa
        trn2 v17.4s, v2.4s, v2.4s
        sli v2.2d, v17.2d, #0x14
        sli v4.8h, v5.8h, #0x5
        trn2 v18.8h, v4.8h, v4.8h
        sli v4.4s, v18.4s, #0xa
        trn2 v18.4s, v4.4s, v4.4s
        sli v4.2d, v18.2d, #0x14
        sli v6.8h, v7.8h, #0x5
        trn2 v19.8h, v6.8h, v6.8h
        sli v6.4s, v19.4s, #0xa
        trn2 v19.4s, v6.4s, v6.4s
        sli v6.2d, v19.2d, #0x14
        tbl v0.16b, { v0.16b }, v30.16b
        tbl v2.16b, { v2.16b }, v30.16b
        tbl v4.16b, { v4.16b }, v30.16b
        tbl v6.16b, { v6.16b }, v30.16b
        ext v20.16b, v0.16b, v2.16b, #0xa
        ext v20.16b, v20.16b, v4.16b, #0x4
        ext v21.16b, v4.16b, v6.16b, #0xa
        st1 { v0.8b }, [x0], #8
        st1 { v20.16b }, [x0], #16
        st1 { v21.16b }, [x0], #16
        subs x3, x3, #0x1
        cbnz x3, Lmlk_poly_compress_d5_loop_start
        ret
        .cfi_endproc

EPILOGUE(_nettle_mlkem_native_poly_compress_d5_aarch64_asm)
