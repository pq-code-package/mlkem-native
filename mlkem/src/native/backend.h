/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */
#ifndef MLK_NATIVE_BACKEND_H
#define MLK_NATIVE_BACKEND_H

/*
 * Default arithmetic backend
 */
#include "../sys.h"

#if defined(MLK_SYS_AARCH64_NEON)
#include "aarch64/backend_aarch64.h"
#endif

/* The x86_64 backend requires toolchain support for the SysV ABI */
#if defined(MLK_SYS_X86_64_AVX2) && defined(MLK_SYSV_ABI_SUPPORTED)
#include "x86_64/backend_x86_64.h"
#endif

#if defined(MLK_SYS_RISCV64_RVV)
#include "riscv64/backend_riscv64.h"
#endif

#if defined(MLK_SYS_PPC64LE_POWER8_VECTOR)
#include "ppc64le/backend_ppc64le.h"
#endif

#endif /* !MLK_NATIVE_BACKEND_H */
