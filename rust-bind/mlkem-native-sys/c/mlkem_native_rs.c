/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/*
 * Every build is a multilevel build, even with one parameter set. The first
 * enabled parameter set emits the level-independent code. Headers shared
 * between inclusions are kept until the end of this unit.
 */
#define MLK_CONFIG_MULTILEVEL_WITH_SHARED
#define MLK_CONFIG_MONOBUILD_KEEP_SHARED_HEADERS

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
