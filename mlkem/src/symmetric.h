/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/* References
 * ==========
 *
 * - [FIPS203]
 *   FIPS 203 Module-Lattice-Based Key-Encapsulation Mechanism Standard
 *   National Institute of Standards and Technology
 *   https://csrc.nist.gov/pubs/fips/203/final
 */

#ifndef MLK_SYMMETRIC_H
#define MLK_SYMMETRIC_H


#include "cbmc.h"
#include "common.h"
#include MLK_FIPS202_HEADER_FILE
#if !defined(MLK_CONFIG_SERIAL_FIPS202_ONLY)
#include MLK_FIPS202X4_HEADER_FILE
#endif

/* MLK_HASH_PK_WITH_MATRIX is set if the public key is hashed while the matrix
 * is sampled, see mlk_gen_matrix_hash_pk(). This needs
 * - FIPS202 headers which provide the low-level Keccak API, see FIPS202.md,
 * - three blocks per entry of the matrix, as the public key has three blocks
 *   per row. */
#if defined(MLK_FIPS202_HAS_KECCAK) && defined(MLK_FIPS202X4_HAS_KECCAK) && \
    MLK_GEN_MATRIX_NBLOCKS == 3
#define MLK_HASH_PK_WITH_MATRIX
#endif

/*
 * MLK_FIPS202_CALL and MLK_FIPS202X4_CALL return 0 if the FIPS202 call
 * succeeded and MLK_ERR_FIPS202_FAIL if it failed.
 *
 * FIPS202 functions are expected to return 0 on success and non-zero on
 * failure. Custom FIPS202 implementations without MLK_CONFIG_FIPS202_CAN_FAIL
 * are the exception: their functions are expected to return void, as they
 * cannot fail, so their calls are always treated as successful.
 *
 * A custom implementation that returns error codes but does not set
 * MLK_CONFIG_FIPS202_CAN_FAIL would have its errors silently ignored. To
 * prevent this, its calls are wrapped in (1 ? (call) : (void)0), which makes
 * the compiler report any call that does not return void (GCC and clang
 * report it with -Wpedantic). With -Wpedantic -Werror, such an implementation
 * therefore fails to build instead of silently ignoring its errors.
 */
#if defined(MLK_CONFIG_FIPS202_CUSTOM_HEADER) && \
    !defined(MLK_CONFIG_FIPS202_CAN_FAIL)
#define MLK_FIPS202_CALL(call) ((1 ? (call) : (void)0), 0)
#else
#define MLK_FIPS202_CALL(call) ((call) == 0 ? 0 : MLK_ERR_FIPS202_FAIL)
#endif

#if defined(MLK_CONFIG_FIPS202X4_CUSTOM_HEADER) && \
    !defined(MLK_CONFIG_FIPS202_CAN_FAIL)
#define MLK_FIPS202X4_CALL(call) ((1 ? (call) : (void)0), 0)
#else
#define MLK_FIPS202X4_CALL(call) ((call) == 0 ? 0 : MLK_ERR_FIPS202_FAIL)
#endif

/* Macros denoting FIPS 203 specific Hash functions */

/* Hash function H, @[FIPS203, Section 4.1, Eq (4.4)] */
#define mlk_hash_h(OUT, IN, INBYTES) \
  MLK_FIPS202_CALL(mlk_sha3_256(OUT, IN, INBYTES))

/* Hash function G, @[FIPS203, Section 4.1, Eq (4.5)] */
#define mlk_hash_g(OUT, IN, INBYTES) \
  MLK_FIPS202_CALL(mlk_sha3_512(OUT, IN, INBYTES))

/* Hash function J, @[FIPS203, Section 4.1, Eq (4.4)] */
#define mlk_hash_j(OUT, IN, INBYTES) \
  MLK_FIPS202_CALL(mlk_shake256(OUT, MLKEM_SYMBYTES, IN, INBYTES))

/* PRF function, @[FIPS203, Section 4.1, Eq (4.3)]
 * Referring to (eq 4.3), `OUT` is assumed to contain `s || b`. */
#define mlk_prf_eta(ETA, OUT, IN) \
  MLK_FIPS202_CALL(               \
      mlk_shake256(OUT, (ETA) * MLKEM_N / 4, IN, MLKEM_SYMBYTES + 1))
#define mlk_prf_eta1(OUT, IN) mlk_prf_eta(MLKEM_ETA1, OUT, IN)
#define mlk_prf_eta2(OUT, IN) mlk_prf_eta(MLKEM_ETA2, OUT, IN)
#define mlk_prf_eta1_x4(OUT, IN)                                          \
  MLK_FIPS202X4_CALL(mlk_shake256x4(                                      \
      (OUT)[0], (OUT)[1], (OUT)[2], (OUT)[3], (MLKEM_ETA1 * MLKEM_N / 4), \
      (IN)[0], (IN)[1], (IN)[2], (IN)[3], MLKEM_SYMBYTES + 1))

/* XOF function, FIPS 203 4.1 */
#define mlk_xof_ctx mlk_shake128ctx
#define mlk_xof_x4_ctx mlk_shake128x4ctx
#define mlk_xof_init(CTX) MLK_FIPS202_CALL(mlk_shake128_init((CTX)))
#define mlk_xof_absorb(CTX, IN, INBYTES) \
  MLK_FIPS202_CALL(mlk_shake128_absorb_once((CTX), (IN), (INBYTES)))
#define mlk_xof_squeezeblocks(BUF, NBLOCKS, CTX) \
  MLK_FIPS202_CALL(mlk_shake128_squeezeblocks((BUF), (NBLOCKS), (CTX)))
#define mlk_xof_release(CTX) MLK_FIPS202_CALL(mlk_shake128_release((CTX)))

#define mlk_xof_x4_init(CTX) MLK_FIPS202X4_CALL(mlk_shake128x4_init((CTX)))
#define mlk_xof_x4_absorb(CTX, IN, INBYTES)                              \
  MLK_FIPS202X4_CALL(mlk_shake128x4_absorb_once((CTX), (IN)[0], (IN)[1], \
                                                (IN)[2], (IN)[3], (INBYTES)))
#define mlk_xof_x4_squeezeblocks(BUF, NBLOCKS, CTX) \
  MLK_FIPS202X4_CALL(mlk_shake128x4_squeezeblocks(  \
      (BUF)[0], (BUF)[1], (BUF)[2], (BUF)[3], (NBLOCKS), (CTX)))
#define mlk_xof_x4_release(CTX) \
  MLK_FIPS202X4_CALL(mlk_shake128x4_release((CTX)))

#define MLK_XOF_RATE SHAKE128_RATE

#endif /* !MLK_SYMMETRIC_H */
