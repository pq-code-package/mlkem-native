/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/*
 * WARNING: This file is auto-generated from scripts/autogen
 *          in the mlkem-native repository.
 *          Do not modify it directly.
 */


#ifndef MLK_TEST_ABICHECK_CHECKS_RISCV32_ALL_H
#define MLK_TEST_ABICHECK_CHECKS_RISCV32_ALL_H

#include <stddef.h>
#include "../abicheck_common.h"

#if defined(MLK_SYS_RISCV32)

#if defined(MLK_SYS_RISCV32_M)
int check_intt_rv32im_fastmul_asm(void);
int check_ntt_rv32im_fastmul_asm(void);
int check_poly_mulcache_compute_rv32im_fastmul_asm(void);
int check_poly_reduce_rv32im_fastmul_asm(void);
int check_poly_tomont_rv32im_fastmul_asm(void);
int check_polyvec_basemul_acc_montgomery_cached_k2_rv32im_fastmul_asm(void);
int check_polyvec_basemul_acc_montgomery_cached_k3_rv32im_fastmul_asm(void);
int check_polyvec_basemul_acc_montgomery_cached_k4_rv32im_fastmul_asm(void);
int check_rej_uniform_rv32im_asm(void);
#endif /* MLK_SYS_RISCV32_M */

static const abicheck_entry_t all_checks[] = {
#if defined(MLK_SYS_RISCV32_M)
    {"intt_rv32im_fastmul_asm", check_intt_rv32im_fastmul_asm},
    {"ntt_rv32im_fastmul_asm", check_ntt_rv32im_fastmul_asm},
    {"poly_mulcache_compute_rv32im_fastmul_asm",
     check_poly_mulcache_compute_rv32im_fastmul_asm},
    {"poly_reduce_rv32im_fastmul_asm", check_poly_reduce_rv32im_fastmul_asm},
    {"poly_tomont_rv32im_fastmul_asm", check_poly_tomont_rv32im_fastmul_asm},
    {"polyvec_basemul_acc_montgomery_cached_k2_rv32im_fastmul_asm",
     check_polyvec_basemul_acc_montgomery_cached_k2_rv32im_fastmul_asm},
    {"polyvec_basemul_acc_montgomery_cached_k3_rv32im_fastmul_asm",
     check_polyvec_basemul_acc_montgomery_cached_k3_rv32im_fastmul_asm},
    {"polyvec_basemul_acc_montgomery_cached_k4_rv32im_fastmul_asm",
     check_polyvec_basemul_acc_montgomery_cached_k4_rv32im_fastmul_asm},
    {"rej_uniform_rv32im_asm", check_rej_uniform_rv32im_asm},
#endif           /* MLK_SYS_RISCV32_M */
    {NULL, NULL} /* Sentinel */
};

#endif /* MLK_SYS_RISCV32 */

#endif /* !MLK_TEST_ABICHECK_CHECKS_RISCV32_ALL_H */
