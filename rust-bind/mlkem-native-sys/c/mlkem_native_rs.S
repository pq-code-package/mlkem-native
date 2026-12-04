/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/* As in mlkem_native_rs.c, every build is a multilevel build. */
#define MLK_CONFIG_MULTILEVEL_WITH_SHARED

#if defined(RUST_BIND_CONFIG_MLKEM512)
#define MLK_CONFIG_PARAMETER_SET 512
#elif defined(RUST_BIND_CONFIG_MLKEM768)
#define MLK_CONFIG_PARAMETER_SET 768
#elif defined(RUST_BIND_CONFIG_MLKEM1024)
#define MLK_CONFIG_PARAMETER_SET 1024
#else
#error An ML-KEM parameter set must be selected
#endif

#include "mlkem_native_asm.S"

/* CFLAGS must not replace mlkem_native_rs_config.h. */
#if !defined(RUST_BIND_CONFIG_H)
#error mlkem-native-sys must be built with mlkem_native_rs_config.h
#endif
