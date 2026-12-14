/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

#ifndef MLK_INTEGRATION_NETTLE_NETTLE_CONFIG_H
#define MLK_INTEGRATION_NETTLE_NETTLE_CONFIG_H

#define MLK_CONFIG_NAMESPACE_PREFIX _nettle_mlkem_native
#define MLK_CONFIG_MULTILEVEL_BUILD
#define MLK_CONFIG_NO_RANDOMIZED_API
#define MLK_CONFIG_EXTERNAL_API_QUALIFIER static

#define MLK_CONFIG_CONTEXT_PARAMETER
#define MLK_CONFIG_CONTEXT_PARAMETER_TYPE struct nettle_mlkem_workspace *
#define MLK_CONFIG_CUSTOM_ALLOC_FREE

#if defined(NETTLE_MLKEM_NATIVE_X86_64)
/* Build the AVX2 callers with baseline C compiler flags. The separate
 * assembly objects are entered only if the capability callback succeeds. */
#define MLK_SYS_X86_64_AVX2
#endif

#if defined(NETTLE_MLKEM_NATIVE_AARCH64) || defined(NETTLE_MLKEM_NATIVE_X86_64)
#define MLK_CONFIG_USE_NATIVE_BACKEND_ARITH
#define MLK_CONFIG_ARITH_BACKEND_FILE "native/backend.h"
#define MLK_CONFIG_USE_NATIVE_BACKEND_FIPS202
#define MLK_CONFIG_FIPS202_BACKEND_FILE "../nettle-fips202.h"
#define MLK_CONFIG_CUSTOM_CAPABILITY_FUNC
#define mlk_sys_check_capability _nettle_mlkem_native_check_capability
#endif /* NETTLE_MLKEM_NATIVE_AARCH64 || NETTLE_MLKEM_NATIVE_X86_64 */

#if HAVE_VALGRIND_MEMCHECK_H
#define MLK_CONFIG_CT_TESTING_ENABLED
#endif

#if !defined(__ASSEMBLER__)
#include <stddef.h>
#include <stdint.h>

#include "src/sys.h"

#if defined(MLK_CONFIG_CUSTOM_CAPABILITY_FUNC)
int _nettle_mlkem_native_check_capability(mlk_sys_cap cap);
#endif

struct nettle_mlkem_workspace
{
  uint8_t *next;
  size_t remaining;
};

static MLK_INLINE void *nettle_mlkem_alloc(struct nettle_mlkem_workspace *ctx,
                                           size_t size)
{
  size_t aligned;
  uint8_t *p;

  if (size > ctx->remaining)
  {
    return NULL;
  }
  aligned = MLK_ALIGN_UP(size);
  if (aligned > ctx->remaining)
  {
    return NULL;
  }

  p = ctx->next;
  ctx->next += aligned;
  ctx->remaining -= aligned;
  return p;
}

static MLK_INLINE void nettle_mlkem_free(struct nettle_mlkem_workspace *ctx,
                                         size_t size)
{
  /* MLK_FREE has already erased the object. The core releases non-NULL
   * allocations in reverse order, including when it unwinds on failure. */
  size_t aligned = MLK_ALIGN_UP(size);
  ctx->next -= aligned;
  ctx->remaining += aligned;
}

#define MLK_CUSTOM_ALLOC(v, T, N, ctx) \
  T *v = (T *)nettle_mlkem_alloc((ctx), sizeof(T) * (N))
#define MLK_CUSTOM_FREE(v, T, N, ctx) nettle_mlkem_free((ctx), sizeof(T) * (N))
#endif /* !__ASSEMBLER__ */

#endif /* !MLK_INTEGRATION_NETTLE_NETTLE_CONFIG_H */
