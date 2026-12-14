C dev/x86_64/src/mlkem_poly_compress_d5_avx2_asm.S
C
C Copyright (c) The mlkem-native project authors
C SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
C
C WARNING: This file is auto-derived from the mlkem-native source file
C   dev/x86_64/src/mlkem_poly_compress_d5_avx2_asm.S using scripts/simpasm. Do not modify it directly.
C

        .text
        ALIGN(4)
PROLOGUE(_nettle_mlkem_native_poly_compress_d5_avx2_asm)
        .cfi_startproc
        movl $0x4ebf4ebf, %eax       # imm = 0x4EBF4EBF
        vmovd %eax, %xmm0
        vpbroadcastd %xmm0, %ymm0
        movl $0x4000400, %eax        # imm = 0x4000400
        vmovd %eax, %xmm1
        vpbroadcastd %xmm1, %ymm1
        movl $0x1f001f, %eax         # imm = 0x1F001F
        vmovd %eax, %xmm2
        vpbroadcastd %xmm2, %ymm2
        movl $0x20012001, %eax       # imm = 0x20012001
        vmovd %eax, %xmm3
        vpbroadcastd %xmm3, %ymm3
        movl $0x4000001, %eax        # imm = 0x4000001
        vmovd %eax, %xmm4
        vpbroadcastd %xmm4, %ymm4
        movl $0xc, %eax
        vmovq %rax, %xmm5
        vpbroadcastq %xmm5, %ymm5
        vmovdqa (%rdx), %ymm6
        vmovdqa (%rsi), %ymm7
        vmovdqa 0x20(%rsi), %ymm8
        vpmulhw %ymm0, %ymm7, %ymm7
        vpmulhw %ymm0, %ymm8, %ymm8
        vpmulhrsw %ymm1, %ymm7, %ymm7
        vpmulhrsw %ymm1, %ymm8, %ymm8
        vpand %ymm2, %ymm7, %ymm7
        vpand %ymm2, %ymm8, %ymm8
        vpackuswb %ymm8, %ymm7, %ymm7
        vpmaddubsw %ymm3, %ymm7, %ymm7
        vpmaddwd %ymm4, %ymm7, %ymm7
        vpsllvd %ymm5, %ymm7, %ymm7
        vpsrlvq %ymm5, %ymm7, %ymm7
        vpshufb %ymm6, %ymm7, %ymm7
        vextracti128 $0x1, %ymm7, %xmm8
        vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
        vmovdqu %xmm7, (%rdi)
        vmovd %xmm8, 0x10(%rdi)
        vmovdqa 0x40(%rsi), %ymm7
        vmovdqa 0x60(%rsi), %ymm8
        vpmulhw %ymm0, %ymm7, %ymm7
        vpmulhw %ymm0, %ymm8, %ymm8
        vpmulhrsw %ymm1, %ymm7, %ymm7
        vpmulhrsw %ymm1, %ymm8, %ymm8
        vpand %ymm2, %ymm7, %ymm7
        vpand %ymm2, %ymm8, %ymm8
        vpackuswb %ymm8, %ymm7, %ymm7
        vpmaddubsw %ymm3, %ymm7, %ymm7
        vpmaddwd %ymm4, %ymm7, %ymm7
        vpsllvd %ymm5, %ymm7, %ymm7
        vpsrlvq %ymm5, %ymm7, %ymm7
        vpshufb %ymm6, %ymm7, %ymm7
        vextracti128 $0x1, %ymm7, %xmm8
        vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
        vmovdqu %xmm7, 0x14(%rdi)
        vmovd %xmm8, 0x24(%rdi)
        vmovdqa 0x80(%rsi), %ymm7
        vmovdqa 0xa0(%rsi), %ymm8
        vpmulhw %ymm0, %ymm7, %ymm7
        vpmulhw %ymm0, %ymm8, %ymm8
        vpmulhrsw %ymm1, %ymm7, %ymm7
        vpmulhrsw %ymm1, %ymm8, %ymm8
        vpand %ymm2, %ymm7, %ymm7
        vpand %ymm2, %ymm8, %ymm8
        vpackuswb %ymm8, %ymm7, %ymm7
        vpmaddubsw %ymm3, %ymm7, %ymm7
        vpmaddwd %ymm4, %ymm7, %ymm7
        vpsllvd %ymm5, %ymm7, %ymm7
        vpsrlvq %ymm5, %ymm7, %ymm7
        vpshufb %ymm6, %ymm7, %ymm7
        vextracti128 $0x1, %ymm7, %xmm8
        vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
        vmovdqu %xmm7, 0x28(%rdi)
        vmovd %xmm8, 0x38(%rdi)
        vmovdqa 0xc0(%rsi), %ymm7
        vmovdqa 0xe0(%rsi), %ymm8
        vpmulhw %ymm0, %ymm7, %ymm7
        vpmulhw %ymm0, %ymm8, %ymm8
        vpmulhrsw %ymm1, %ymm7, %ymm7
        vpmulhrsw %ymm1, %ymm8, %ymm8
        vpand %ymm2, %ymm7, %ymm7
        vpand %ymm2, %ymm8, %ymm8
        vpackuswb %ymm8, %ymm7, %ymm7
        vpmaddubsw %ymm3, %ymm7, %ymm7
        vpmaddwd %ymm4, %ymm7, %ymm7
        vpsllvd %ymm5, %ymm7, %ymm7
        vpsrlvq %ymm5, %ymm7, %ymm7
        vpshufb %ymm6, %ymm7, %ymm7
        vextracti128 $0x1, %ymm7, %xmm8
        vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
        vmovdqu %xmm7, 0x3c(%rdi)
        vmovd %xmm8, 0x4c(%rdi)
        vmovdqa 0x100(%rsi), %ymm7
        vmovdqa 0x120(%rsi), %ymm8
        vpmulhw %ymm0, %ymm7, %ymm7
        vpmulhw %ymm0, %ymm8, %ymm8
        vpmulhrsw %ymm1, %ymm7, %ymm7
        vpmulhrsw %ymm1, %ymm8, %ymm8
        vpand %ymm2, %ymm7, %ymm7
        vpand %ymm2, %ymm8, %ymm8
        vpackuswb %ymm8, %ymm7, %ymm7
        vpmaddubsw %ymm3, %ymm7, %ymm7
        vpmaddwd %ymm4, %ymm7, %ymm7
        vpsllvd %ymm5, %ymm7, %ymm7
        vpsrlvq %ymm5, %ymm7, %ymm7
        vpshufb %ymm6, %ymm7, %ymm7
        vextracti128 $0x1, %ymm7, %xmm8
        vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
        vmovdqu %xmm7, 0x50(%rdi)
        vmovd %xmm8, 0x60(%rdi)
        vmovdqa 0x140(%rsi), %ymm7
        vmovdqa 0x160(%rsi), %ymm8
        vpmulhw %ymm0, %ymm7, %ymm7
        vpmulhw %ymm0, %ymm8, %ymm8
        vpmulhrsw %ymm1, %ymm7, %ymm7
        vpmulhrsw %ymm1, %ymm8, %ymm8
        vpand %ymm2, %ymm7, %ymm7
        vpand %ymm2, %ymm8, %ymm8
        vpackuswb %ymm8, %ymm7, %ymm7
        vpmaddubsw %ymm3, %ymm7, %ymm7
        vpmaddwd %ymm4, %ymm7, %ymm7
        vpsllvd %ymm5, %ymm7, %ymm7
        vpsrlvq %ymm5, %ymm7, %ymm7
        vpshufb %ymm6, %ymm7, %ymm7
        vextracti128 $0x1, %ymm7, %xmm8
        vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
        vmovdqu %xmm7, 0x64(%rdi)
        vmovd %xmm8, 0x74(%rdi)
        vmovdqa 0x180(%rsi), %ymm7
        vmovdqa 0x1a0(%rsi), %ymm8
        vpmulhw %ymm0, %ymm7, %ymm7
        vpmulhw %ymm0, %ymm8, %ymm8
        vpmulhrsw %ymm1, %ymm7, %ymm7
        vpmulhrsw %ymm1, %ymm8, %ymm8
        vpand %ymm2, %ymm7, %ymm7
        vpand %ymm2, %ymm8, %ymm8
        vpackuswb %ymm8, %ymm7, %ymm7
        vpmaddubsw %ymm3, %ymm7, %ymm7
        vpmaddwd %ymm4, %ymm7, %ymm7
        vpsllvd %ymm5, %ymm7, %ymm7
        vpsrlvq %ymm5, %ymm7, %ymm7
        vpshufb %ymm6, %ymm7, %ymm7
        vextracti128 $0x1, %ymm7, %xmm8
        vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
        vmovdqu %xmm7, 0x78(%rdi)
        vmovd %xmm8, 0x88(%rdi)
        vmovdqa 0x1c0(%rsi), %ymm7
        vmovdqa 0x1e0(%rsi), %ymm8
        vpmulhw %ymm0, %ymm7, %ymm7
        vpmulhw %ymm0, %ymm8, %ymm8
        vpmulhrsw %ymm1, %ymm7, %ymm7
        vpmulhrsw %ymm1, %ymm8, %ymm8
        vpand %ymm2, %ymm7, %ymm7
        vpand %ymm2, %ymm8, %ymm8
        vpackuswb %ymm8, %ymm7, %ymm7
        vpmaddubsw %ymm3, %ymm7, %ymm7
        vpmaddwd %ymm4, %ymm7, %ymm7
        vpsllvd %ymm5, %ymm7, %ymm7
        vpsrlvq %ymm5, %ymm7, %ymm7
        vpshufb %ymm6, %ymm7, %ymm7
        vextracti128 $0x1, %ymm7, %xmm8
        vpblendvb %xmm6, %xmm8, %xmm7, %xmm7
        vmovdqu %xmm7, 0x8c(%rdi)
        vmovd %xmm8, 0x9c(%rdi)
        vzeroupper
        retq
        .cfi_endproc

EPILOGUE(_nettle_mlkem_native_poly_compress_d5_avx2_asm)
