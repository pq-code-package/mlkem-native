/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

#ifndef MLK_FIPS202_NATIVE_AARCH64_X2_V84A_H
#define MLK_FIPS202_NATIVE_AARCH64_X2_V84A_H

#if !defined(MLK_SYS_AARCH64_SHA3)
#error This backend can only be used if SHA3 extensions are available.
#endif

/* Part of backend API */
#define MLK_USE_NATIVE_FIPS202_X4
/* Guard for assembly file */
/* Only needed if the built-in FIPS202-x4 code is used. */
#if !defined(MLK_CONFIG_FIPS202_CUSTOM_HEADER) && \
    !defined(MLK_CONFIG_SERIAL_FIPS202_ONLY)
#define MLK_FIPS202_AARCH64_NEED_X2_V84A

#if !defined(__ASSEMBLER__)
#include "../api.h"
#include "src/fips202_native_aarch64.h"
MLK_MUST_CHECK_RETURN_VALUE
static MLK_INLINE int mlk_keccak_f1600_x4_native(uint64_t *state)
{
  if (!mlk_sys_check_capability(MLK_SYS_CAP_AARCH64_NEON) ||
      !mlk_sys_check_capability(MLK_SYS_CAP_AARCH64_SHA3))
  {
    return MLK_NATIVE_FUNC_FALLBACK;
  }

  mlk_keccak_f1600_x2_v84a_aarch64_asm(state + 0 * 25,
                                       mlk_keccakf1600_round_constants);
  mlk_keccak_f1600_x2_v84a_aarch64_asm(state + 2 * 25,
                                       mlk_keccakf1600_round_constants);
  return MLK_NATIVE_FUNC_SUCCESS;
}
#endif /* !__ASSEMBLER__ */

#endif /* !MLK_CONFIG_FIPS202_CUSTOM_HEADER && !MLK_CONFIG_SERIAL_FIPS202_ONLY \
        */
#endif /* !MLK_FIPS202_NATIVE_AARCH64_X2_V84A_H */
