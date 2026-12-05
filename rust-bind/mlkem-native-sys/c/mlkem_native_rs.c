/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

#if defined(RUST_BIND_CONFIG_MULTILEVEL)

/*
 * The first enabled parameter set emits level-independent code. Headers
 * shared between inclusions are retained through the end of this unit.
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
#if !defined(RUST_BIND_CONFIG_MLKEM512)
#undef MLK_CONFIG_MULTILEVEL_WITH_SHARED
#define MLK_CONFIG_MULTILEVEL_NO_SHARED
#endif
#endif /* RUST_BIND_CONFIG_MLKEM768 */

#if defined(RUST_BIND_CONFIG_MLKEM1024)
#define MLK_CONFIG_PARAMETER_SET 1024
#include "mlkem_native.c"
#undef MLK_CONFIG_PARAMETER_SET
#endif

#undef MLK_CONFIG_MULTILEVEL_NO_SHARED

#else /* RUST_BIND_CONFIG_MULTILEVEL */

#if defined(RUST_BIND_CONFIG_MLKEM512)
#define MLK_CONFIG_PARAMETER_SET 512
#elif defined(RUST_BIND_CONFIG_MLKEM768)
#define MLK_CONFIG_PARAMETER_SET 768
#elif defined(RUST_BIND_CONFIG_MLKEM1024)
#define MLK_CONFIG_PARAMETER_SET 1024
#else
#error An ML-KEM parameter set must be selected
#endif

#include "mlkem_native.c"

#endif /* !RUST_BIND_CONFIG_MULTILEVEL */
