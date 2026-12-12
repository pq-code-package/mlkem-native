/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/*
 * Check each inclusion against mlkem_native.h, from which autogen generates
 * the Rust declarations.
 */
#define MLK_CHECK_APIS

/*
 * With more than one parameter set, build.rs sets RUST_BIND_CONFIG_MULTILEVEL
 * and this is a multilevel build: the first enabled parameter set emits the
 * level-independent code, and headers shared between inclusions are kept
 * until the end of this unit. With one parameter set, it is a plain build,
 * as mlkem_native_config.h recommends.
 */
#if defined(RUST_BIND_CONFIG_MULTILEVEL)
#define MLK_CONFIG_MULTILEVEL_WITH_SHARED
#define MLK_CONFIG_MONOBUILD_KEEP_SHARED_HEADERS
#endif

#if defined(RUST_BIND_CONFIG_MLKEM512)
#define MLK_CONFIG_PARAMETER_SET 512
#include "mlkem_native.c"
#undef MLK_CONFIG_PARAMETER_SET
#undef MLK_CONFIG_MULTILEVEL_WITH_SHARED
#define MLK_CONFIG_MULTILEVEL_NO_SHARED
#endif /* RUST_BIND_CONFIG_MLKEM512 */

#if defined(RUST_BIND_CONFIG_MLKEM768)
#define MLK_CONFIG_PARAMETER_SET 768
#include "mlkem_native.c"
#undef MLK_CONFIG_PARAMETER_SET
#undef MLK_CONFIG_MULTILEVEL_WITH_SHARED
#define MLK_CONFIG_MULTILEVEL_NO_SHARED
#endif /* RUST_BIND_CONFIG_MLKEM768 */

#if defined(RUST_BIND_CONFIG_MLKEM1024)
#define MLK_CONFIG_PARAMETER_SET 1024
#include "mlkem_native.c"
#undef MLK_CONFIG_PARAMETER_SET
#endif

/* CFLAGS must not replace mlkem_native_rs_config.h. */
#if !defined(RUST_BIND_CONFIG_H)
#error mlkem-native-sys must be built with mlkem_native_rs_config.h
#endif
