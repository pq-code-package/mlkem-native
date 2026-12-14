/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

#ifndef MLK_INTEGRATION_NETTLE_NETTLE_FIPS202_H
#define MLK_INTEGRATION_NETTLE_NETTLE_FIPS202_H

/* The imported assembly implements these profiles. Always use the same
 * callers, even when the application enables more instructions in CFLAGS. */
#if defined(NETTLE_MLKEM_NATIVE_AARCH64)
#include "src/fips202/native/aarch64/x1_scalar.h"
#include "src/fips202/native/aarch64/x4_v8a_scalar.h"
#elif defined(NETTLE_MLKEM_NATIVE_X86_64)
#include "src/fips202/native/x86_64/keccak_f1600_x4_avx2.h"
#endif

#endif /* !MLK_INTEGRATION_NETTLE_NETTLE_FIPS202_H */
