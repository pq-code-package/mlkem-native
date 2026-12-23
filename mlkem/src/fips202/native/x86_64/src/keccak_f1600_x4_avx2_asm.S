/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */
#include "../../../../common.h"

#if defined(MLK_SYS_X86_64_AVX2) && \
    defined(MLK_FIPS202_X86_64_NEED_X4_AVX2) && \
    !defined(MLK_CONFIG_MULTILEVEL_NO_SHARED)
/*yaml
  Name: keccak_f1600_x4_avx2_asm
  Description: x86_64 AVX2 Keccak-f[1600] permutation for four sequential states
  Signature: void mlk_keccak_f1600_x4_avx2_asm(uint64_t states[100], const uint64_t rc[24], const uint64_t rho8[4], const uint64_t rho56[4])
  ABI:
    Architecture: x86_64
    CallingConvention: SysV
    Features: [AVX2]
    rdi:
      type: buffer
      size_bytes: 800
      permissions: read/write
      c_parameter: uint64_t states[100]
      description: Four sequential Keccak states (4 x 25 x uint64_t)
    rsi:
      type: buffer
      size_bytes: 192
      permissions: read-only
      c_parameter: const uint64_t rc[24]
      description: Round constants (24 x uint64_t)
    rdx:
      type: buffer
      size_bytes: 32
      permissions: read-only
      c_parameter: const uint64_t rho8[4]
      description: Rotation constant rho8 (4 x uint64_t)
    rcx:
      type: buffer
      size_bytes: 32
      permissions: read-only
      c_parameter: const uint64_t rho56[4]
      description: Rotation constant rho56 (4 x uint64_t)
*/


/*
 * WARNING: This file is auto-derived from the mlkem-native source file
 *   dev/fips202/x86_64/src/keccak_f1600_x4_avx2_asm.S using scripts/simpasm. Do not modify it directly.
 */

.text
.balign 4
.global MLK_ASM_NAMESPACE(keccak_f1600_x4_avx2_asm)
MLK_ASM_FN_SYMBOL(keccak_f1600_x4_avx2_asm)

        .cfi_startproc
        movq %rsp, %r11
        .cfi_def_cfa_register %r11
        andq $-0x20, %rsp
        subq $0x300, %rsp            # imm = 0x300
        vpxor %ymm5, %ymm5, %ymm5
        vpxor %ymm6, %ymm6, %ymm6
        vpxor %ymm7, %ymm7, %ymm7
        vpxor %ymm8, %ymm8, %ymm8
        vpxor %ymm9, %ymm9, %ymm9
        vmovdqu (%rdi), %xmm1
        vmovdqu 0xc8(%rdi), %xmm15
        vinserti128 $0x1, 0x190(%rdi), %ymm1, %ymm1
        vinserti128 $0x1, 0x258(%rdi), %ymm15, %ymm15
        vpunpcklqdq %ymm15, %ymm1, %ymm0 # ymm0 = ymm1[0],ymm15[0],ymm1[2],ymm15[2]
        vpunpckhqdq %ymm15, %ymm1, %ymm1 # ymm1 = ymm1[1],ymm15[1],ymm1[3],ymm15[3]
        vmovdqu %ymm0, (%rsp)
        vmovdqu %ymm1, 0x20(%rsp)
        vpxor %ymm0, %ymm5, %ymm5
        vpxor %ymm1, %ymm6, %ymm6
        vmovdqu 0x10(%rdi), %xmm1
        vmovdqu 0xd8(%rdi), %xmm15
        vinserti128 $0x1, 0x1a0(%rdi), %ymm1, %ymm1
        vinserti128 $0x1, 0x268(%rdi), %ymm15, %ymm15
        vpunpcklqdq %ymm15, %ymm1, %ymm0 # ymm0 = ymm1[0],ymm15[0],ymm1[2],ymm15[2]
        vpunpckhqdq %ymm15, %ymm1, %ymm1 # ymm1 = ymm1[1],ymm15[1],ymm1[3],ymm15[3]
        vmovdqu %ymm0, 0x40(%rsp)
        vmovdqu %ymm1, 0x60(%rsp)
        vpxor %ymm0, %ymm7, %ymm7
        vpxor %ymm1, %ymm8, %ymm8
        vmovdqu 0x20(%rdi), %xmm1
        vmovdqu 0xe8(%rdi), %xmm15
        vinserti128 $0x1, 0x1b0(%rdi), %ymm1, %ymm1
        vinserti128 $0x1, 0x278(%rdi), %ymm15, %ymm15
        vpunpcklqdq %ymm15, %ymm1, %ymm0 # ymm0 = ymm1[0],ymm15[0],ymm1[2],ymm15[2]
        vpunpckhqdq %ymm15, %ymm1, %ymm1 # ymm1 = ymm1[1],ymm15[1],ymm1[3],ymm15[3]
        vmovdqu %ymm0, 0x80(%rsp)
        vmovdqu %ymm1, 0xa0(%rsp)
        vpxor %ymm0, %ymm9, %ymm9
        vpxor %ymm1, %ymm5, %ymm5
        vmovdqu 0x30(%rdi), %xmm1
        vmovdqu 0xf8(%rdi), %xmm15
        vinserti128 $0x1, 0x1c0(%rdi), %ymm1, %ymm1
        vinserti128 $0x1, 0x288(%rdi), %ymm15, %ymm15
        vpunpcklqdq %ymm15, %ymm1, %ymm0 # ymm0 = ymm1[0],ymm15[0],ymm1[2],ymm15[2]
        vpunpckhqdq %ymm15, %ymm1, %ymm1 # ymm1 = ymm1[1],ymm15[1],ymm1[3],ymm15[3]
        vmovdqu %ymm0, 0xc0(%rsp)
        vmovdqu %ymm1, 0xe0(%rsp)
        vpxor %ymm0, %ymm6, %ymm6
        vpxor %ymm1, %ymm7, %ymm7
        vmovdqu 0x40(%rdi), %xmm1
        vmovdqu 0x108(%rdi), %xmm15
        vinserti128 $0x1, 0x1d0(%rdi), %ymm1, %ymm1
        vinserti128 $0x1, 0x298(%rdi), %ymm15, %ymm15
        vpunpcklqdq %ymm15, %ymm1, %ymm0 # ymm0 = ymm1[0],ymm15[0],ymm1[2],ymm15[2]
        vpunpckhqdq %ymm15, %ymm1, %ymm1 # ymm1 = ymm1[1],ymm15[1],ymm1[3],ymm15[3]
        vmovdqu %ymm0, 0x100(%rsp)
        vmovdqu %ymm1, 0x120(%rsp)
        vpxor %ymm0, %ymm8, %ymm8
        vpxor %ymm1, %ymm9, %ymm9
        vmovdqu 0x50(%rdi), %xmm1
        vmovdqu 0x118(%rdi), %xmm15
        vinserti128 $0x1, 0x1e0(%rdi), %ymm1, %ymm1
        vinserti128 $0x1, 0x2a8(%rdi), %ymm15, %ymm15
        vpunpcklqdq %ymm15, %ymm1, %ymm0 # ymm0 = ymm1[0],ymm15[0],ymm1[2],ymm15[2]
        vpunpckhqdq %ymm15, %ymm1, %ymm1 # ymm1 = ymm1[1],ymm15[1],ymm1[3],ymm15[3]
        vmovdqu %ymm0, 0x140(%rsp)
        vmovdqu %ymm1, 0x160(%rsp)
        vpxor %ymm0, %ymm5, %ymm5
        vpxor %ymm1, %ymm6, %ymm6
        vmovdqu 0x60(%rdi), %xmm1
        vmovdqu 0x128(%rdi), %xmm15
        vinserti128 $0x1, 0x1f0(%rdi), %ymm1, %ymm1
        vinserti128 $0x1, 0x2b8(%rdi), %ymm15, %ymm15
        vpunpcklqdq %ymm15, %ymm1, %ymm0 # ymm0 = ymm1[0],ymm15[0],ymm1[2],ymm15[2]
        vpunpckhqdq %ymm15, %ymm1, %ymm1 # ymm1 = ymm1[1],ymm15[1],ymm1[3],ymm15[3]
        vmovdqu %ymm0, 0x180(%rsp)
        vmovdqu %ymm1, 0x1a0(%rsp)
        vpxor %ymm0, %ymm7, %ymm7
        vpxor %ymm1, %ymm8, %ymm8
        vmovdqu 0x70(%rdi), %xmm1
        vmovdqu 0x138(%rdi), %xmm15
        vinserti128 $0x1, 0x200(%rdi), %ymm1, %ymm1
        vinserti128 $0x1, 0x2c8(%rdi), %ymm15, %ymm15
        vpunpcklqdq %ymm15, %ymm1, %ymm0 # ymm0 = ymm1[0],ymm15[0],ymm1[2],ymm15[2]
        vpunpckhqdq %ymm15, %ymm1, %ymm1 # ymm1 = ymm1[1],ymm15[1],ymm1[3],ymm15[3]
        vmovdqu %ymm0, 0x1c0(%rsp)
        vmovdqu %ymm1, 0x1e0(%rsp)
        vpxor %ymm0, %ymm9, %ymm9
        vpxor %ymm1, %ymm5, %ymm5
        vmovdqu 0x80(%rdi), %xmm1
        vmovdqu 0x148(%rdi), %xmm15
        vinserti128 $0x1, 0x210(%rdi), %ymm1, %ymm1
        vinserti128 $0x1, 0x2d8(%rdi), %ymm15, %ymm15
        vpunpcklqdq %ymm15, %ymm1, %ymm0 # ymm0 = ymm1[0],ymm15[0],ymm1[2],ymm15[2]
        vpunpckhqdq %ymm15, %ymm1, %ymm1 # ymm1 = ymm1[1],ymm15[1],ymm1[3],ymm15[3]
        vmovdqu %ymm0, 0x200(%rsp)
        vmovdqu %ymm1, 0x220(%rsp)
        vpxor %ymm0, %ymm6, %ymm6
        vpxor %ymm1, %ymm7, %ymm7
        vmovdqu 0x90(%rdi), %xmm1
        vmovdqu 0x158(%rdi), %xmm15
        vinserti128 $0x1, 0x220(%rdi), %ymm1, %ymm1
        vinserti128 $0x1, 0x2e8(%rdi), %ymm15, %ymm15
        vpunpcklqdq %ymm15, %ymm1, %ymm0 # ymm0 = ymm1[0],ymm15[0],ymm1[2],ymm15[2]
        vpunpckhqdq %ymm15, %ymm1, %ymm1 # ymm1 = ymm1[1],ymm15[1],ymm1[3],ymm15[3]
        vmovdqu %ymm0, 0x240(%rsp)
        vmovdqu %ymm1, 0x260(%rsp)
        vpxor %ymm0, %ymm8, %ymm8
        vpxor %ymm1, %ymm9, %ymm9
        vmovdqu 0xa0(%rdi), %xmm1
        vmovdqu 0x168(%rdi), %xmm15
        vinserti128 $0x1, 0x230(%rdi), %ymm1, %ymm1
        vinserti128 $0x1, 0x2f8(%rdi), %ymm15, %ymm15
        vpunpcklqdq %ymm15, %ymm1, %ymm0 # ymm0 = ymm1[0],ymm15[0],ymm1[2],ymm15[2]
        vpunpckhqdq %ymm15, %ymm1, %ymm1 # ymm1 = ymm1[1],ymm15[1],ymm1[3],ymm15[3]
        vmovdqu 0xb0(%rdi), %xmm3
        vmovdqu 0x178(%rdi), %xmm15
        vinserti128 $0x1, 0x240(%rdi), %ymm3, %ymm3
        vinserti128 $0x1, 0x308(%rdi), %ymm15, %ymm15
        vpunpcklqdq %ymm15, %ymm3, %ymm2 # ymm2 = ymm3[0],ymm15[0],ymm3[2],ymm15[2]
        vpunpckhqdq %ymm15, %ymm3, %ymm3 # ymm3 = ymm3[1],ymm15[1],ymm3[3],ymm15[3]
        vmovq 0xc0(%rdi), %xmm4
        vmovq 0x250(%rdi), %xmm15
        vpinsrq $0x1, 0x188(%rdi), %xmm4, %xmm4
        vpinsrq $0x1, 0x318(%rdi), %xmm15, %xmm15
        vinserti128 $0x1, %xmm15, %ymm4, %ymm4
        movq $0x0, %r10

Lmlk_keccak_f1600_x4_avx2:
        vpxor %ymm0, %ymm5, %ymm5
        vpxor %ymm1, %ymm6, %ymm6
        vpxor %ymm2, %ymm7, %ymm7
        vpxor %ymm3, %ymm8, %ymm8
        vpxor %ymm4, %ymm9, %ymm9
        vpsrlq $0x3f, %ymm6, %ymm15
        vpaddq %ymm6, %ymm6, %ymm10
        vpor %ymm15, %ymm10, %ymm10
        vpxor %ymm9, %ymm10, %ymm10
        vpsrlq $0x3f, %ymm7, %ymm15
        vpaddq %ymm7, %ymm7, %ymm11
        vpor %ymm15, %ymm11, %ymm11
        vpxor %ymm5, %ymm11, %ymm11
        vpsrlq $0x3f, %ymm8, %ymm15
        vpaddq %ymm8, %ymm8, %ymm12
        vpor %ymm15, %ymm12, %ymm12
        vpxor %ymm6, %ymm12, %ymm12
        vpsrlq $0x3f, %ymm9, %ymm15
        vpaddq %ymm9, %ymm9, %ymm13
        vpor %ymm15, %ymm13, %ymm13
        vpxor %ymm7, %ymm13, %ymm13
        vpsrlq $0x3f, %ymm5, %ymm15
        vpaddq %ymm5, %ymm5, %ymm14
        vpor %ymm15, %ymm14, %ymm14
        vpxor %ymm8, %ymm14, %ymm14
        vpxor (%rsp), %ymm10, %ymm5
        vpxor 0xc0(%rsp), %ymm11, %ymm6
        vpsrlq $0x14, %ymm6, %ymm15
        vpsllq $0x2c, %ymm6, %ymm6
        vpor %ymm6, %ymm15, %ymm6
        vpxor 0x180(%rsp), %ymm12, %ymm7
        vpsrlq $0x15, %ymm7, %ymm15
        vpsllq $0x2b, %ymm7, %ymm7
        vpor %ymm7, %ymm15, %ymm7
        vpxor 0x240(%rsp), %ymm13, %ymm8
        vpsrlq $0x2b, %ymm8, %ymm15
        vpsllq $0x15, %ymm8, %ymm8
        vpor %ymm8, %ymm15, %ymm8
        vpxor %ymm4, %ymm14, %ymm4
        vpsrlq $0x32, %ymm4, %ymm15
        vpsllq $0xe, %ymm4, %ymm4
        vpor %ymm4, %ymm15, %ymm4
        vpxor %ymm2, %ymm12, %ymm2
        vpsrlq $0x3, %ymm2, %ymm15
        vpsllq $0x3d, %ymm2, %ymm2
        vpor %ymm2, %ymm15, %ymm2
        vpxor 0x60(%rsp), %ymm13, %ymm9
        vpsrlq $0x24, %ymm9, %ymm15
        vpsllq $0x1c, %ymm9, %ymm9
        vpor %ymm9, %ymm15, %ymm9
        vpandn %ymm8, %ymm7, %ymm15
        vpxor %ymm6, %ymm15, %ymm15
        vmovdqu %ymm15, 0x180(%rsp)
        vpandn %ymm4, %ymm8, %ymm15
        vpxor %ymm7, %ymm15, %ymm15
        vmovdqu %ymm15, 0x280(%rsp)
        vpandn %ymm5, %ymm4, %ymm15
        vpxor %ymm8, %ymm15, %ymm15
        vmovdqu %ymm15, 0xc0(%rsp)
        vpxor 0x120(%rsp), %ymm14, %ymm8
        vpsrlq $0x2c, %ymm8, %ymm15
        vpsllq $0x14, %ymm8, %ymm8
        vpor %ymm8, %ymm15, %ymm8
        vpandn %ymm6, %ymm5, %ymm15
        vpxor %ymm4, %ymm15, %ymm15
        vmovdqu %ymm15, 0x240(%rsp)
        vpxor 0x140(%rsp), %ymm10, %ymm4
        vpsrlq $0x3d, %ymm4, %ymm15
        vpsllq $0x3, %ymm4, %ymm4
        vpor %ymm4, %ymm15, %ymm4
        vpandn %ymm7, %ymm6, %ymm15
        vpxor %ymm5, %ymm15, %ymm15
        vpbroadcastq (%rsi), %ymm5
        vpxor %ymm5, %ymm15, %ymm15
        vmovdqu %ymm15, (%rsp)
        vpxor 0x200(%rsp), %ymm11, %ymm5
        vpsrlq $0x13, %ymm5, %ymm15
        vpsllq $0x2d, %ymm5, %ymm5
        vpor %ymm5, %ymm15, %ymm5
        vpxor %ymm0, %ymm10, %ymm0
        vpsrlq $0x2e, %ymm0, %ymm15
        vpsllq $0x12, %ymm0, %ymm0
        vpor %ymm0, %ymm15, %ymm0
        vpandn %ymm4, %ymm8, %ymm15
        vpxor %ymm9, %ymm15, %ymm15
        vmovdqu %ymm15, 0x200(%rsp)
        vpxor 0x20(%rsp), %ymm11, %ymm6
        vpsrlq $0x3f, %ymm6, %ymm15
        vpaddq %ymm6, %ymm6, %ymm6
        vpor %ymm6, %ymm15, %ymm6
        vpandn %ymm5, %ymm4, %ymm15
        vpxor %ymm8, %ymm15, %ymm15
        vmovdqu %ymm15, 0x60(%rsp)
        vpxor 0xe0(%rsp), %ymm12, %ymm7
        vpsrlq $0x3a, %ymm7, %ymm15
        vpsllq $0x6, %ymm7, %ymm7
        vpor %ymm7, %ymm15, %ymm7
        vpandn %ymm2, %ymm5, %ymm15
        vpxor %ymm4, %ymm15, %ymm15
        vmovdqu %ymm15, 0x140(%rsp)
        vpxor 0x1a0(%rsp), %ymm13, %ymm4
        vpsrlq $0x27, %ymm4, %ymm15
        vpsllq $0x19, %ymm4, %ymm4
        vpor %ymm4, %ymm15, %ymm4
        vpandn %ymm9, %ymm2, %ymm15
        vpxor %ymm5, %ymm15, %ymm15
        vmovdqu %ymm15, 0x2a0(%rsp)
        vpxor 0x260(%rsp), %ymm14, %ymm5
        vpshufb (%rdx), %ymm5, %ymm5
        vpandn %ymm8, %ymm9, %ymm15
        vpxor %ymm2, %ymm15, %ymm15
        vmovdqu %ymm15, 0x120(%rsp)
        vpxor %ymm3, %ymm13, %ymm3
        vpshufb (%rcx), %ymm3, %ymm3
        vpandn %ymm4, %ymm7, %ymm15
        vpxor %ymm6, %ymm15, %ymm15
        vmovdqu %ymm15, 0xe0(%rsp)
        vpxor 0x80(%rsp), %ymm14, %ymm8
        vpsrlq $0x25, %ymm8, %ymm15
        vpsllq $0x1b, %ymm8, %ymm8
        vpor %ymm8, %ymm15, %ymm8
        vpandn %ymm5, %ymm4, %ymm15
        vpxor %ymm7, %ymm15, %ymm15
        vmovdqu %ymm15, 0x260(%rsp)
        vpxor 0xa0(%rsp), %ymm10, %ymm9
        vpsrlq $0x1c, %ymm9, %ymm15
        vpsllq $0x24, %ymm9, %ymm9
        vpor %ymm9, %ymm15, %ymm9
        vpandn %ymm0, %ymm5, %ymm15
        vpxor %ymm4, %ymm15, %ymm15
        vmovdqu %ymm15, 0x20(%rsp)
        vpxor 0x160(%rsp), %ymm11, %ymm2
        vpsrlq $0x36, %ymm2, %ymm15
        vpsllq $0xa, %ymm2, %ymm2
        vpor %ymm2, %ymm15, %ymm2
        vpandn %ymm6, %ymm0, %ymm15
        vpxor %ymm5, %ymm15, %ymm15
        vmovdqu %ymm15, 0x1a0(%rsp)
        vpxor 0x220(%rsp), %ymm12, %ymm4
        vpsrlq $0x31, %ymm4, %ymm15
        vpsllq $0xf, %ymm4, %ymm4
        vpor %ymm4, %ymm15, %ymm4
        vpandn %ymm7, %ymm6, %ymm15
        vpxor %ymm0, %ymm15, %ymm15
        vmovdqu %ymm15, 0x2c0(%rsp)
        vpxor 0x40(%rsp), %ymm12, %ymm12
        vpsrlq $0x2, %ymm12, %ymm15
        vpsllq $0x3e, %ymm12, %ymm12
        vpor %ymm12, %ymm15, %ymm12
        vpandn %ymm2, %ymm9, %ymm5
        vpxor %ymm5, %ymm8, %ymm5
        vmovdqu %ymm5, 0x2e0(%rsp)
        vpxor (%rsp), %ymm5, %ymm5
        vpxor 0x200(%rsp), %ymm5, %ymm5
        vpxor 0xe0(%rsp), %ymm5, %ymm5
        vpxor 0x100(%rsp), %ymm13, %ymm13
        vpsrlq $0x9, %ymm13, %ymm15
        vpsllq $0x37, %ymm13, %ymm13
        vpor %ymm13, %ymm15, %ymm13
        vpandn %ymm4, %ymm2, %ymm6
        vpxor %ymm6, %ymm9, %ymm6
        vmovdqu %ymm6, 0xa0(%rsp)
        vpxor 0x180(%rsp), %ymm6, %ymm6
        vpxor 0x60(%rsp), %ymm6, %ymm6
        vpxor 0x260(%rsp), %ymm6, %ymm6
        vpxor 0x1c0(%rsp), %ymm14, %ymm14
        vpsrlq $0x19, %ymm14, %ymm15
        vpsllq $0x27, %ymm14, %ymm14
        vpor %ymm14, %ymm15, %ymm14
        vpandn %ymm3, %ymm4, %ymm7
        vpxor %ymm2, %ymm7, %ymm7
        vmovdqu %ymm7, 0x220(%rsp)
        vpxor 0x280(%rsp), %ymm7, %ymm7
        vpxor 0x140(%rsp), %ymm7, %ymm7
        vpxor 0x20(%rsp), %ymm7, %ymm7
        vpxor 0x1e0(%rsp), %ymm10, %ymm10
        vpsrlq $0x17, %ymm10, %ymm15
        vpsllq $0x29, %ymm10, %ymm10
        vpor %ymm10, %ymm15, %ymm10
        vpandn %ymm9, %ymm8, %ymm9
        vpxor %ymm3, %ymm9, %ymm9
        vmovdqu %ymm9, 0x160(%rsp)
        vpxor 0x240(%rsp), %ymm9, %ymm9
        vpxor 0x120(%rsp), %ymm9, %ymm9
        vpxor 0x2c0(%rsp), %ymm9, %ymm9
        vpxor %ymm1, %ymm11, %ymm1
        vpsrlq $0x3e, %ymm1, %ymm15
        vpsllq $0x2, %ymm1, %ymm1
        vpor %ymm1, %ymm15, %ymm1
        vpandn %ymm8, %ymm3, %ymm8
        vpxor %ymm4, %ymm8, %ymm8
        vmovdqu %ymm8, 0x80(%rsp)
        vpxor 0xc0(%rsp), %ymm8, %ymm8
        vpxor 0x2a0(%rsp), %ymm8, %ymm8
        vpxor 0x1a0(%rsp), %ymm8, %ymm8
        vpandn %ymm14, %ymm13, %ymm0
        vpxor %ymm0, %ymm12, %ymm0
        vpandn %ymm1, %ymm10, %ymm2
        vpxor %ymm2, %ymm14, %ymm2
        vpandn %ymm12, %ymm1, %ymm3
        vpxor %ymm3, %ymm10, %ymm3
        vpandn %ymm13, %ymm12, %ymm4
        vpxor %ymm1, %ymm4, %ymm4
        vpandn %ymm10, %ymm14, %ymm1
        vpxor %ymm1, %ymm13, %ymm1
        vpxor %ymm0, %ymm5, %ymm5
        vpxor %ymm1, %ymm6, %ymm6
        vpxor %ymm2, %ymm7, %ymm7
        vpxor %ymm3, %ymm8, %ymm8
        vpxor %ymm4, %ymm9, %ymm9
        vpsrlq $0x3f, %ymm6, %ymm15
        vpaddq %ymm6, %ymm6, %ymm10
        vpor %ymm15, %ymm10, %ymm10
        vpxor %ymm9, %ymm10, %ymm10
        vpsrlq $0x3f, %ymm7, %ymm15
        vpaddq %ymm7, %ymm7, %ymm11
        vpor %ymm15, %ymm11, %ymm11
        vpxor %ymm5, %ymm11, %ymm11
        vpsrlq $0x3f, %ymm8, %ymm15
        vpaddq %ymm8, %ymm8, %ymm12
        vpor %ymm15, %ymm12, %ymm12
        vpxor %ymm6, %ymm12, %ymm12
        vpsrlq $0x3f, %ymm9, %ymm15
        vpaddq %ymm9, %ymm9, %ymm13
        vpor %ymm15, %ymm13, %ymm13
        vpxor %ymm7, %ymm13, %ymm13
        vpsrlq $0x3f, %ymm5, %ymm15
        vpaddq %ymm5, %ymm5, %ymm14
        vpor %ymm15, %ymm14, %ymm14
        vpxor %ymm8, %ymm14, %ymm14
        vpxor (%rsp), %ymm10, %ymm5
        vpxor 0x60(%rsp), %ymm11, %ymm6
        vpsrlq $0x14, %ymm6, %ymm15
        vpsllq $0x2c, %ymm6, %ymm6
        vpor %ymm6, %ymm15, %ymm6
        vpxor 0x20(%rsp), %ymm12, %ymm7
        vpsrlq $0x15, %ymm7, %ymm15
        vpsllq $0x2b, %ymm7, %ymm7
        vpor %ymm7, %ymm15, %ymm7
        vpxor 0x80(%rsp), %ymm13, %ymm8
        vpsrlq $0x2b, %ymm8, %ymm15
        vpsllq $0x15, %ymm8, %ymm8
        vpor %ymm8, %ymm15, %ymm8
        vpxor %ymm4, %ymm14, %ymm4
        vpsrlq $0x32, %ymm4, %ymm15
        vpsllq $0xe, %ymm4, %ymm4
        vpor %ymm4, %ymm15, %ymm4
        vpxor %ymm2, %ymm12, %ymm2
        vpsrlq $0x3, %ymm2, %ymm15
        vpsllq $0x3d, %ymm2, %ymm2
        vpor %ymm2, %ymm15, %ymm2
        vpxor 0xc0(%rsp), %ymm13, %ymm9
        vpsrlq $0x24, %ymm9, %ymm15
        vpsllq $0x1c, %ymm9, %ymm9
        vpor %ymm9, %ymm15, %ymm9
        vpandn %ymm8, %ymm7, %ymm15
        vpxor %ymm6, %ymm15, %ymm15
        vmovdqu %ymm15, 0x20(%rsp)
        vpandn %ymm4, %ymm8, %ymm15
        vpxor %ymm7, %ymm15, %ymm15
        vmovdqu %ymm15, 0x40(%rsp)
        vpandn %ymm5, %ymm4, %ymm15
        vpxor %ymm8, %ymm15, %ymm15
        vmovdqu %ymm15, 0x60(%rsp)
        vpxor 0x120(%rsp), %ymm14, %ymm8
        vpsrlq $0x2c, %ymm8, %ymm15
        vpsllq $0x14, %ymm8, %ymm8
        vpor %ymm8, %ymm15, %ymm8
        vpandn %ymm6, %ymm5, %ymm15
        vpxor %ymm4, %ymm15, %ymm15
        vmovdqu %ymm15, 0x80(%rsp)
        vpxor 0xe0(%rsp), %ymm10, %ymm4
        vpsrlq $0x3d, %ymm4, %ymm15
        vpsllq $0x3, %ymm4, %ymm4
        vpor %ymm4, %ymm15, %ymm4
        vpandn %ymm7, %ymm6, %ymm15
        vpxor %ymm5, %ymm15, %ymm15
        vpbroadcastq 0x8(%rsi), %ymm5
        vpxor %ymm5, %ymm15, %ymm15
        vmovdqu %ymm15, (%rsp)
        vpxor 0xa0(%rsp), %ymm11, %ymm5
        vpsrlq $0x13, %ymm5, %ymm15
        vpsllq $0x2d, %ymm5, %ymm5
        vpor %ymm5, %ymm15, %ymm5
        vpxor %ymm0, %ymm10, %ymm0
        vpsrlq $0x2e, %ymm0, %ymm15
        vpsllq $0x12, %ymm0, %ymm0
        vpor %ymm0, %ymm15, %ymm0
        vpandn %ymm4, %ymm8, %ymm15
        vpxor %ymm9, %ymm15, %ymm15
        vmovdqu %ymm15, 0xa0(%rsp)
        vpxor 0x180(%rsp), %ymm11, %ymm6
        vpsrlq $0x3f, %ymm6, %ymm15
        vpaddq %ymm6, %ymm6, %ymm6
        vpor %ymm6, %ymm15, %ymm6
        vpandn %ymm5, %ymm4, %ymm15
        vpxor %ymm8, %ymm15, %ymm15
        vmovdqu %ymm15, 0xc0(%rsp)
        vpxor 0x140(%rsp), %ymm12, %ymm7
        vpsrlq $0x3a, %ymm7, %ymm15
        vpsllq $0x6, %ymm7, %ymm7
        vpor %ymm7, %ymm15, %ymm7
        vpandn %ymm2, %ymm5, %ymm15
        vpxor %ymm4, %ymm15, %ymm15
        vmovdqu %ymm15, 0xe0(%rsp)
        vpxor 0x1a0(%rsp), %ymm13, %ymm4
        vpsrlq $0x27, %ymm4, %ymm15
        vpsllq $0x19, %ymm4, %ymm4
        vpor %ymm4, %ymm15, %ymm4
        vpandn %ymm9, %ymm2, %ymm15
        vpxor %ymm5, %ymm15, %ymm15
        vmovdqu %ymm15, 0x100(%rsp)
        vpxor 0x160(%rsp), %ymm14, %ymm5
        vpshufb (%rdx), %ymm5, %ymm5
        vpandn %ymm8, %ymm9, %ymm15
        vpxor %ymm2, %ymm15, %ymm15
        vmovdqu %ymm15, 0x120(%rsp)
        vpxor %ymm3, %ymm13, %ymm3
        vpshufb (%rcx), %ymm3, %ymm3
        vpandn %ymm4, %ymm7, %ymm15
        vpxor %ymm6, %ymm15, %ymm15
        vmovdqu %ymm15, 0x140(%rsp)
        vpxor 0x240(%rsp), %ymm14, %ymm8
        vpsrlq $0x25, %ymm8, %ymm15
        vpsllq $0x1b, %ymm8, %ymm8
        vpor %ymm8, %ymm15, %ymm8
        vpandn %ymm5, %ymm4, %ymm15
        vpxor %ymm7, %ymm15, %ymm15
        vmovdqu %ymm15, 0x160(%rsp)
        vpxor 0x200(%rsp), %ymm10, %ymm9
        vpsrlq $0x1c, %ymm9, %ymm15
        vpsllq $0x24, %ymm9, %ymm9
        vpor %ymm9, %ymm15, %ymm9
        vpandn %ymm0, %ymm5, %ymm15
        vpxor %ymm4, %ymm15, %ymm15
        vmovdqu %ymm15, 0x180(%rsp)
        vpxor 0x260(%rsp), %ymm11, %ymm2
        vpsrlq $0x36, %ymm2, %ymm15
        vpsllq $0xa, %ymm2, %ymm2
        vpor %ymm2, %ymm15, %ymm2
        vpandn %ymm6, %ymm0, %ymm15
        vpxor %ymm5, %ymm15, %ymm15
        vmovdqu %ymm15, 0x1a0(%rsp)
        vpxor 0x220(%rsp), %ymm12, %ymm4
        vpsrlq $0x31, %ymm4, %ymm15
        vpsllq $0xf, %ymm4, %ymm4
        vpor %ymm4, %ymm15, %ymm4
        vpandn %ymm7, %ymm6, %ymm15
        vpxor %ymm0, %ymm15, %ymm15
        vmovdqu %ymm15, 0x1c0(%rsp)
        vpxor 0x280(%rsp), %ymm12, %ymm12
        vpsrlq $0x2, %ymm12, %ymm15
        vpsllq $0x3e, %ymm12, %ymm12
        vpor %ymm12, %ymm15, %ymm12
        vpandn %ymm2, %ymm9, %ymm5
        vpxor %ymm5, %ymm8, %ymm5
        vmovdqu %ymm5, 0x1e0(%rsp)
        vpxor (%rsp), %ymm5, %ymm5
        vpxor 0xa0(%rsp), %ymm5, %ymm5
        vpxor 0x140(%rsp), %ymm5, %ymm5
        vpxor 0x2a0(%rsp), %ymm13, %ymm13
        vpsrlq $0x9, %ymm13, %ymm15
        vpsllq $0x37, %ymm13, %ymm13
        vpor %ymm13, %ymm15, %ymm13
        vpandn %ymm4, %ymm2, %ymm6
        vpxor %ymm6, %ymm9, %ymm6
        vmovdqu %ymm6, 0x200(%rsp)
        vpxor 0x20(%rsp), %ymm6, %ymm6
        vpxor 0xc0(%rsp), %ymm6, %ymm6
        vpxor 0x160(%rsp), %ymm6, %ymm6
        vpxor 0x2c0(%rsp), %ymm14, %ymm14
        vpsrlq $0x19, %ymm14, %ymm15
        vpsllq $0x27, %ymm14, %ymm14
        vpor %ymm14, %ymm15, %ymm14
        vpandn %ymm3, %ymm4, %ymm7
        vpxor %ymm2, %ymm7, %ymm7
        vmovdqu %ymm7, 0x220(%rsp)
        vpxor 0x40(%rsp), %ymm7, %ymm7
        vpxor 0xe0(%rsp), %ymm7, %ymm7
        vpxor 0x180(%rsp), %ymm7, %ymm7
        vpxor 0x2e0(%rsp), %ymm10, %ymm10
        vpsrlq $0x17, %ymm10, %ymm15
        vpsllq $0x29, %ymm10, %ymm10
        vpor %ymm10, %ymm15, %ymm10
        vpandn %ymm9, %ymm8, %ymm9
        vpxor %ymm3, %ymm9, %ymm9
        vmovdqu %ymm9, 0x260(%rsp)
        vpxor 0x80(%rsp), %ymm9, %ymm9
        vpxor 0x120(%rsp), %ymm9, %ymm9
        vpxor 0x1c0(%rsp), %ymm9, %ymm9
        vpxor %ymm1, %ymm11, %ymm1
        vpsrlq $0x3e, %ymm1, %ymm15
        vpsllq $0x2, %ymm1, %ymm1
        vpor %ymm1, %ymm15, %ymm1
        vpandn %ymm8, %ymm3, %ymm8
        vpxor %ymm4, %ymm8, %ymm8
        vmovdqu %ymm8, 0x240(%rsp)
        vpxor 0x60(%rsp), %ymm8, %ymm8
        vpxor 0x100(%rsp), %ymm8, %ymm8
        vpxor 0x1a0(%rsp), %ymm8, %ymm8
        vpandn %ymm14, %ymm13, %ymm0
        vpxor %ymm0, %ymm12, %ymm0
        vpandn %ymm1, %ymm10, %ymm2
        vpxor %ymm2, %ymm14, %ymm2
        vpandn %ymm12, %ymm1, %ymm3
        vpxor %ymm3, %ymm10, %ymm3
        vpandn %ymm13, %ymm12, %ymm4
        vpxor %ymm1, %ymm4, %ymm4
        vpandn %ymm10, %ymm14, %ymm1
        vpxor %ymm1, %ymm13, %ymm1
        addq $0x10, %rsi
        addq $0x1, %r10
        cmpq $0xc, %r10
        jne Lmlk_keccak_f1600_x4_avx2
        vpunpcklqdq %ymm1, %ymm0, %ymm5 # ymm5 = ymm0[0],ymm1[0],ymm0[2],ymm1[2]
        vpunpckhqdq %ymm1, %ymm0, %ymm6 # ymm6 = ymm0[1],ymm1[1],ymm0[3],ymm1[3]
        vpunpcklqdq %ymm3, %ymm2, %ymm7 # ymm7 = ymm2[0],ymm3[0],ymm2[2],ymm3[2]
        vpunpckhqdq %ymm3, %ymm2, %ymm8 # ymm8 = ymm2[1],ymm3[1],ymm2[3],ymm3[3]
        vperm2i128 $0x20, %ymm7, %ymm5, %ymm0 # ymm0 = ymm5[0,1],ymm7[0,1]
        vperm2i128 $0x20, %ymm8, %ymm6, %ymm1 # ymm1 = ymm6[0,1],ymm8[0,1]
        vperm2i128 $0x31, %ymm7, %ymm5, %ymm2 # ymm2 = ymm5[2,3],ymm7[2,3]
        vperm2i128 $0x31, %ymm8, %ymm6, %ymm3 # ymm3 = ymm6[2,3],ymm8[2,3]
        vmovdqu %ymm0, 0xa0(%rdi)
        vmovdqu %ymm1, 0x168(%rdi)
        vmovdqu %ymm2, 0x230(%rdi)
        vmovdqu %ymm3, 0x2f8(%rdi)
        vextracti128 $0x1, %ymm4, %xmm5
        vmovq %xmm4, 0xc0(%rdi)
        vmovhpd %xmm4, 0x188(%rdi)
        vmovq %xmm5, 0x250(%rdi)
        vmovhpd %xmm5, 0x318(%rdi)
        vmovdqu (%rsp), %ymm0
        vmovdqu 0x20(%rsp), %ymm1
        vmovdqu 0x40(%rsp), %ymm2
        vmovdqu 0x60(%rsp), %ymm3
        vpunpcklqdq %ymm1, %ymm0, %ymm5 # ymm5 = ymm0[0],ymm1[0],ymm0[2],ymm1[2]
        vpunpckhqdq %ymm1, %ymm0, %ymm6 # ymm6 = ymm0[1],ymm1[1],ymm0[3],ymm1[3]
        vpunpcklqdq %ymm3, %ymm2, %ymm7 # ymm7 = ymm2[0],ymm3[0],ymm2[2],ymm3[2]
        vpunpckhqdq %ymm3, %ymm2, %ymm8 # ymm8 = ymm2[1],ymm3[1],ymm2[3],ymm3[3]
        vperm2i128 $0x20, %ymm7, %ymm5, %ymm0 # ymm0 = ymm5[0,1],ymm7[0,1]
        vperm2i128 $0x20, %ymm8, %ymm6, %ymm1 # ymm1 = ymm6[0,1],ymm8[0,1]
        vperm2i128 $0x31, %ymm7, %ymm5, %ymm2 # ymm2 = ymm5[2,3],ymm7[2,3]
        vperm2i128 $0x31, %ymm8, %ymm6, %ymm3 # ymm3 = ymm6[2,3],ymm8[2,3]
        vmovdqu %ymm0, (%rdi)
        vmovdqu %ymm1, 0xc8(%rdi)
        vmovdqu %ymm2, 0x190(%rdi)
        vmovdqu %ymm3, 0x258(%rdi)
        vmovdqu 0x80(%rsp), %ymm0
        vmovdqu 0xa0(%rsp), %ymm1
        vmovdqu 0xc0(%rsp), %ymm2
        vmovdqu 0xe0(%rsp), %ymm3
        vpunpcklqdq %ymm1, %ymm0, %ymm5 # ymm5 = ymm0[0],ymm1[0],ymm0[2],ymm1[2]
        vpunpckhqdq %ymm1, %ymm0, %ymm6 # ymm6 = ymm0[1],ymm1[1],ymm0[3],ymm1[3]
        vpunpcklqdq %ymm3, %ymm2, %ymm7 # ymm7 = ymm2[0],ymm3[0],ymm2[2],ymm3[2]
        vpunpckhqdq %ymm3, %ymm2, %ymm8 # ymm8 = ymm2[1],ymm3[1],ymm2[3],ymm3[3]
        vperm2i128 $0x20, %ymm7, %ymm5, %ymm0 # ymm0 = ymm5[0,1],ymm7[0,1]
        vperm2i128 $0x20, %ymm8, %ymm6, %ymm1 # ymm1 = ymm6[0,1],ymm8[0,1]
        vperm2i128 $0x31, %ymm7, %ymm5, %ymm2 # ymm2 = ymm5[2,3],ymm7[2,3]
        vperm2i128 $0x31, %ymm8, %ymm6, %ymm3 # ymm3 = ymm6[2,3],ymm8[2,3]
        vmovdqu %ymm0, 0x20(%rdi)
        vmovdqu %ymm1, 0xe8(%rdi)
        vmovdqu %ymm2, 0x1b0(%rdi)
        vmovdqu %ymm3, 0x278(%rdi)
        vmovdqu 0x100(%rsp), %ymm0
        vmovdqu 0x120(%rsp), %ymm1
        vmovdqu 0x140(%rsp), %ymm2
        vmovdqu 0x160(%rsp), %ymm3
        vpunpcklqdq %ymm1, %ymm0, %ymm5 # ymm5 = ymm0[0],ymm1[0],ymm0[2],ymm1[2]
        vpunpckhqdq %ymm1, %ymm0, %ymm6 # ymm6 = ymm0[1],ymm1[1],ymm0[3],ymm1[3]
        vpunpcklqdq %ymm3, %ymm2, %ymm7 # ymm7 = ymm2[0],ymm3[0],ymm2[2],ymm3[2]
        vpunpckhqdq %ymm3, %ymm2, %ymm8 # ymm8 = ymm2[1],ymm3[1],ymm2[3],ymm3[3]
        vperm2i128 $0x20, %ymm7, %ymm5, %ymm0 # ymm0 = ymm5[0,1],ymm7[0,1]
        vperm2i128 $0x20, %ymm8, %ymm6, %ymm1 # ymm1 = ymm6[0,1],ymm8[0,1]
        vperm2i128 $0x31, %ymm7, %ymm5, %ymm2 # ymm2 = ymm5[2,3],ymm7[2,3]
        vperm2i128 $0x31, %ymm8, %ymm6, %ymm3 # ymm3 = ymm6[2,3],ymm8[2,3]
        vmovdqu %ymm0, 0x40(%rdi)
        vmovdqu %ymm1, 0x108(%rdi)
        vmovdqu %ymm2, 0x1d0(%rdi)
        vmovdqu %ymm3, 0x298(%rdi)
        vmovdqu 0x180(%rsp), %ymm0
        vmovdqu 0x1a0(%rsp), %ymm1
        vmovdqu 0x1c0(%rsp), %ymm2
        vmovdqu 0x1e0(%rsp), %ymm3
        vpunpcklqdq %ymm1, %ymm0, %ymm5 # ymm5 = ymm0[0],ymm1[0],ymm0[2],ymm1[2]
        vpunpckhqdq %ymm1, %ymm0, %ymm6 # ymm6 = ymm0[1],ymm1[1],ymm0[3],ymm1[3]
        vpunpcklqdq %ymm3, %ymm2, %ymm7 # ymm7 = ymm2[0],ymm3[0],ymm2[2],ymm3[2]
        vpunpckhqdq %ymm3, %ymm2, %ymm8 # ymm8 = ymm2[1],ymm3[1],ymm2[3],ymm3[3]
        vperm2i128 $0x20, %ymm7, %ymm5, %ymm0 # ymm0 = ymm5[0,1],ymm7[0,1]
        vperm2i128 $0x20, %ymm8, %ymm6, %ymm1 # ymm1 = ymm6[0,1],ymm8[0,1]
        vperm2i128 $0x31, %ymm7, %ymm5, %ymm2 # ymm2 = ymm5[2,3],ymm7[2,3]
        vperm2i128 $0x31, %ymm8, %ymm6, %ymm3 # ymm3 = ymm6[2,3],ymm8[2,3]
        vmovdqu %ymm0, 0x60(%rdi)
        vmovdqu %ymm1, 0x128(%rdi)
        vmovdqu %ymm2, 0x1f0(%rdi)
        vmovdqu %ymm3, 0x2b8(%rdi)
        vmovdqu 0x200(%rsp), %ymm0
        vmovdqu 0x220(%rsp), %ymm1
        vmovdqu 0x240(%rsp), %ymm2
        vmovdqu 0x260(%rsp), %ymm3
        vpunpcklqdq %ymm1, %ymm0, %ymm5 # ymm5 = ymm0[0],ymm1[0],ymm0[2],ymm1[2]
        vpunpckhqdq %ymm1, %ymm0, %ymm6 # ymm6 = ymm0[1],ymm1[1],ymm0[3],ymm1[3]
        vpunpcklqdq %ymm3, %ymm2, %ymm7 # ymm7 = ymm2[0],ymm3[0],ymm2[2],ymm3[2]
        vpunpckhqdq %ymm3, %ymm2, %ymm8 # ymm8 = ymm2[1],ymm3[1],ymm2[3],ymm3[3]
        vperm2i128 $0x20, %ymm7, %ymm5, %ymm0 # ymm0 = ymm5[0,1],ymm7[0,1]
        vperm2i128 $0x20, %ymm8, %ymm6, %ymm1 # ymm1 = ymm6[0,1],ymm8[0,1]
        vperm2i128 $0x31, %ymm7, %ymm5, %ymm2 # ymm2 = ymm5[2,3],ymm7[2,3]
        vperm2i128 $0x31, %ymm8, %ymm6, %ymm3 # ymm3 = ymm6[2,3],ymm8[2,3]
        vmovdqu %ymm0, 0x80(%rdi)
        vmovdqu %ymm1, 0x148(%rdi)
        vmovdqu %ymm2, 0x210(%rdi)
        vmovdqu %ymm3, 0x2d8(%rdi)
        vpxor %ymm0, %ymm0, %ymm0
        vmovdqu %ymm0, (%rsp)
        vmovdqu %ymm0, 0x20(%rsp)
        vmovdqu %ymm0, 0x40(%rsp)
        vmovdqu %ymm0, 0x60(%rsp)
        vmovdqu %ymm0, 0x80(%rsp)
        vmovdqu %ymm0, 0xa0(%rsp)
        vmovdqu %ymm0, 0xc0(%rsp)
        vmovdqu %ymm0, 0xe0(%rsp)
        vmovdqu %ymm0, 0x100(%rsp)
        vmovdqu %ymm0, 0x120(%rsp)
        vmovdqu %ymm0, 0x140(%rsp)
        vmovdqu %ymm0, 0x160(%rsp)
        vmovdqu %ymm0, 0x180(%rsp)
        vmovdqu %ymm0, 0x1a0(%rsp)
        vmovdqu %ymm0, 0x1c0(%rsp)
        vmovdqu %ymm0, 0x1e0(%rsp)
        vmovdqu %ymm0, 0x200(%rsp)
        vmovdqu %ymm0, 0x220(%rsp)
        vmovdqu %ymm0, 0x240(%rsp)
        vmovdqu %ymm0, 0x260(%rsp)
        vmovdqu %ymm0, 0x280(%rsp)
        vmovdqu %ymm0, 0x2a0(%rsp)
        vmovdqu %ymm0, 0x2c0(%rsp)
        vmovdqu %ymm0, 0x2e0(%rsp)
        vzeroupper
        movq %r11, %rsp
        .cfi_def_cfa_register %rsp
        retq
        .cfi_endproc

MLK_ASM_FN_SIZE(keccak_f1600_x4_avx2_asm)

#endif /* MLK_SYS_X86_64_AVX2 && MLK_FIPS202_X86_64_NEED_X4_AVX2 && \
          !MLK_CONFIG_MULTILEVEL_NO_SHARED */

#if defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
