/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/*
 * Some C compilers do not expose target feature macros while preprocessing
 * assembly. build.rs records the complete x86-64 backend feature set here.
 */
#if defined(RUST_BIND_CONFIG_TARGET_ARCH_X86_64) && \
    defined(RUST_BIND_CONFIG_TARGET_FEATURE_AVX2) && \
    defined(RUST_BIND_CONFIG_TARGET_FEATURE_BMI2) && \
    defined(RUST_BIND_CONFIG_TARGET_FEATURE_POPCNT)
#if !defined(__AVX2__)
#define __AVX2__ 1
#endif
#if !defined(__BMI2__)
#define __BMI2__ 1
#endif
#if !defined(__POPCNT__)
#define __POPCNT__ 1
#endif
#if defined(RUST_BIND_CONFIG_TARGET_FEATURE_AVX512F) &&  \
    defined(RUST_BIND_CONFIG_TARGET_FEATURE_AVX512VL) && \
    defined(RUST_BIND_CONFIG_TARGET_FEATURE_AVX512DQ)
#if !defined(__AVX512F__)
#define __AVX512F__ 1
#endif
#if !defined(__AVX512VL__)
#define __AVX512VL__ 1
#endif
#if !defined(__AVX512DQ__)
#define __AVX512DQ__ 1
#endif
#endif /* RUST_BIND_CONFIG_TARGET_FEATURE_AVX512F && \
          RUST_BIND_CONFIG_TARGET_FEATURE_AVX512VL && \
          RUST_BIND_CONFIG_TARGET_FEATURE_AVX512DQ */
#endif /* RUST_BIND_CONFIG_TARGET_ARCH_X86_64 && \
          RUST_BIND_CONFIG_TARGET_FEATURE_AVX2 && \
          RUST_BIND_CONFIG_TARGET_FEATURE_BMI2 && \
          RUST_BIND_CONFIG_TARGET_FEATURE_POPCNT */

#if defined(RUST_BIND_CONFIG_MULTILEVEL)
#define MLK_CONFIG_MULTILEVEL_WITH_SHARED
#endif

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
