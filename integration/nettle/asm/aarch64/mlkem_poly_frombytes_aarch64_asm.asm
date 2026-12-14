C dev/aarch64_opt/src/mlkem_poly_frombytes_aarch64_asm.S
C
C Copyright (c) The mlkem-native project authors
C SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
C
C WARNING: This file is auto-derived from the mlkem-native source file
C   dev/aarch64_opt/src/mlkem_poly_frombytes_aarch64_asm.S using scripts/simpasm. Do not modify it directly.
C

        .text
        ALIGN(4)
PROLOGUE(_nettle_mlkem_native_poly_frombytes_aarch64_asm)
        .cfi_startproc
        movi v16.16b, #0xf
        mov x2, #0x8                // =8

Lmlk_poly_frombytes_loop_start:
        ld3 { v0.16b, v1.16b, v2.16b }, [x1], #48
        and v3.16b, v1.16b, v16.16b
        zip1 v4.16b, v0.16b, v3.16b
        zip2 v6.16b, v0.16b, v3.16b
        zip1 v5.16b, v1.16b, v2.16b
        zip2 v7.16b, v1.16b, v2.16b
        ushr v5.8h, v5.8h, #0x4
        ushr v7.8h, v7.8h, #0x4
        st2 { v4.8h, v5.8h }, [x0], #32
        st2 { v6.8h, v7.8h }, [x0], #32
        subs x2, x2, #0x1
        cbnz x2, Lmlk_poly_frombytes_loop_start
        ret
        .cfi_endproc

EPILOGUE(_nettle_mlkem_native_poly_frombytes_aarch64_asm)
