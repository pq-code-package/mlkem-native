/*
 * Copyright (c) The mlkem-native project authors
 * Copyright (c) The mldsa-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

#ifndef MLK_NATIVE_RV32IM_FASTMUL_H
#define MLK_NATIVE_RV32IM_FASTMUL_H

#if !defined(MLK_SYS_RISCV32_M)
#error This backend can only be used on RV32 targets with the M extension.
#endif

/*
 * Arithmetic backend for the RISC-V RV32-IM ISA and the ILP32, ILP32F, and
 * ILP32D family of ABIs. This is the default arithmetic backend selected by
 * mlkem/src/native/meta.h on RV32IM targets.
 *
 * The assembly has fixed control flow and secret-independent memory
 * addresses. Constant-time use also relies on the target's 32-bit multiplier
 * executing RV32M mul and mulh with data-independent latency. RV32IM does not
 * architecturally guarantee this property; integrators must establish it for
 * the selected core. HOL-Light proves functional correctness, memory safety,
 * and secret-independent execution subject to that multiplier assumption.
 * CBMC proves that these C wrappers satisfy the native arithmetic contracts.
 */

/* Identifier for this backend so that source and assembly files
 * in the build can be appropriately guarded. */
#define MLK_ARITH_BACKEND_RV32IM

#define MLK_RV32IM_NEED_FASTMUL

#if !defined(__ASSEMBLER__)
#include "../api.h"
#include "src/arith_native_rv32im.h"
#endif

#endif /* !MLK_NATIVE_RV32IM_FASTMUL_H */
