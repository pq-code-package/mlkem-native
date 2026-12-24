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

#ifndef MLK_SAMPLING_H
#define MLK_SAMPLING_H

#include "cbmc.h"
#include "common.h"
#include "poly.h"

#if defined(MLK_CONFIG_MULTILEVEL_WITH_SHARED) || MLKEM_ETA1 == 2 || \
    !defined(MLK_CONFIG_NO_ENCAPS_API) || !defined(MLK_CONFIG_NO_DECAPS_API)
#define mlk_poly_cbd2 MLK_NAMESPACE(poly_cbd2)
/**
 * Given an array of uniformly random bytes, compute a polynomial with
 * coefficients distributed according to a centered binomial distribution
 * with parameter eta=2.
 *
 * @spec{Implements @[FIPS203, Algorithm 8, SamplePolyCBD_2].}
 *
 * @param[out] r   Output polynomial.
 * @param[in]  buf Input byte array.
 */
MLK_INTERNAL_API
void mlk_poly_cbd2(mlk_poly *r, const uint8_t buf[2 * MLKEM_N / 4]);
#endif /* MLK_CONFIG_MULTILEVEL_WITH_SHARED || MLKEM_ETA1 == 2 || \
          !MLK_CONFIG_NO_ENCAPS_API || !MLK_CONFIG_NO_DECAPS_API */

#if defined(MLK_CONFIG_MULTILEVEL_WITH_SHARED) || MLKEM_ETA1 == 3
#define mlk_poly_cbd3 MLK_NAMESPACE(poly_cbd3)
/**
 * Given an array of uniformly random bytes, compute a polynomial with
 * coefficients distributed according to a centered binomial distribution
 * with parameter eta=3.
 *
 * This function is only needed for ML-KEM-512.
 *
 * @spec{Implements @[FIPS203, Algorithm 8, SamplePolyCBD_3].}
 *
 * @param[out] r   Output polynomial.
 * @param[in]  buf Input byte array.
 */
MLK_INTERNAL_API
void mlk_poly_cbd3(mlk_poly *r, const uint8_t buf[3 * MLKEM_N / 4]);
#endif /* MLK_CONFIG_MULTILEVEL_WITH_SHARED || MLKEM_ETA1 == 3 */

#if !defined(MLK_CONFIG_SERIAL_FIPS202_ONLY)
#define mlk_poly_rej_uniform_x4 MLK_NAMESPACE(poly_rej_uniform_x4)
/**
 * Generate four polynomials using rejection sampling on (pseudo-)uniformly
 * random bytes sampled from a seed.
 *
 * @spec{Implements @[FIPS203, Algorithm 7, SampleNTT].}
 *
 * @param[out] vec0 Polynomial to be sampled.
 * @param[out] vec1 Polynomial to be sampled.
 * @param[out] vec2 Polynomial to be sampled.
 * @param[out] vec3 Polynomial to be sampled.
 * @param[in]  seed Consecutive array of 4 seed buffers of size
 *                  MLKEM_SYMBYTES + 2 each, plus padding for alignment.
 *
 * @return 0 on success, or MLK_ERR_FIPS202_FAIL if a custom FIPS202
 *         implementation (MLK_CONFIG_FIPS202_CAN_FAIL) reported a failure.
 */
MLK_INTERNAL_API
MLK_MUST_CHECK_RETURN_VALUE
int mlk_poly_rej_uniform_x4(mlk_poly *vec0, mlk_poly *vec1, mlk_poly *vec2,
                            mlk_poly *vec3,
                            uint8_t seed[4][MLK_ALIGN_UP(MLKEM_SYMBYTES + 2)])
__contract__(
  requires(memory_no_alias(vec0, sizeof(mlk_poly)))
  requires(memory_no_alias(vec1, sizeof(mlk_poly)))
  requires(memory_no_alias(vec2, sizeof(mlk_poly)))
  requires(memory_no_alias(vec3, sizeof(mlk_poly)))
  requires(memory_no_alias(seed, 4 * MLK_ALIGN_UP(MLKEM_SYMBYTES + 2)))
  assigns(memory_slice(vec0, sizeof(mlk_poly)))
  assigns(memory_slice(vec1, sizeof(mlk_poly)))
  assigns(memory_slice(vec2, sizeof(mlk_poly)))
  assigns(memory_slice(vec3, sizeof(mlk_poly)))
  ensures(return_value == 0 || return_value == MLK_ERR_FIPS202_FAIL)
  ensures(return_value == 0 ==> array_bound(vec0->coeffs, 0, MLKEM_N, 0, MLKEM_Q))
  ensures(return_value == 0 ==> array_bound(vec1->coeffs, 0, MLKEM_N, 0, MLKEM_Q))
  ensures(return_value == 0 ==> array_bound(vec2->coeffs, 0, MLKEM_N, 0, MLKEM_Q))
  ensures(return_value == 0 ==> array_bound(vec3->coeffs, 0, MLKEM_N, 0, MLKEM_Q)));
#endif /* !MLK_CONFIG_SERIAL_FIPS202_ONLY */

#if defined(MLK_CONFIG_DECAPS_MATRIX_PREFIXES) &&   \
    defined(MLK_CONFIG_DECAPS_KECCAK_BATCHING) &&   \
    !defined(MLK_CONFIG_SERIAL_FIPS202_ONLY) &&     \
    !defined(MLK_CONFIG_FIPS202_CUSTOM_HEADER) &&   \
    !defined(MLK_CONFIG_FIPS202X4_CUSTOM_HEADER) && \
    !defined(MLK_CONFIG_NO_DECAPS_API) &&           \
    !defined(MLK_CONFIG_MULTILEVEL_WITH_SHARED) &&  \
    !defined(MLK_CONFIG_MULTILEVEL_NO_SHARED)
#define mlk_poly_rej_uniform_prefix MLK_NAMESPACE(poly_rej_uniform_prefix)
/**
 * Sample one matrix polynomial from a public SHAKE128 prefix.
 * Return 1 if all coefficients were sampled, or 0 if the caller must
 * regenerate the entry from its seed. The buffer may be partially written
 * on return 0. The prefix length must be a multiple of three and <= 4096.
 */
MLK_INTERNAL_API
MLK_MUST_CHECK_RETURN_VALUE
int mlk_poly_rej_uniform_prefix(mlk_poly *entry, const uint8_t *prefix,
                                unsigned prefix_len)
__contract__(
  requires(prefix_len <= 4096 && prefix_len % 3 == 0)
  requires(memory_no_alias(entry, sizeof(mlk_poly)))
  requires(memory_no_alias(prefix, prefix_len))
  assigns(memory_slice(entry, sizeof(mlk_poly)))
  ensures(return_value == 0 || return_value == 1)
  ensures(return_value == 1 ==> array_bound(entry->coeffs, 0, MLKEM_N, 0, MLKEM_Q)));
#endif /* MLK_CONFIG_DECAPS_MATRIX_PREFIXES &&                                 \
          MLK_CONFIG_DECAPS_KECCAK_BATCHING && !MLK_CONFIG_SERIAL_FIPS202_ONLY \
          && !MLK_CONFIG_FIPS202_CUSTOM_HEADER &&                              \
          !MLK_CONFIG_FIPS202X4_CUSTOM_HEADER && !MLK_CONFIG_NO_DECAPS_API &&  \
          !MLK_CONFIG_MULTILEVEL_WITH_SHARED &&                                \
          !MLK_CONFIG_MULTILEVEL_NO_SHARED */

#define mlk_poly_rej_uniform MLK_NAMESPACE(poly_rej_uniform)
/**
 * Generate a polynomial using rejection sampling on (pseudo-)uniformly
 * random bytes sampled from a seed.
 *
 * @spec{Implements @[FIPS203, Algorithm 7, SampleNTT].}
 *
 * @param[out] entry Polynomial to be sampled.
 * @param[in]  seed  Seed buffer of size MLKEM_SYMBYTES + 2.
 *
 * @return 0 on success, or MLK_ERR_FIPS202_FAIL if a custom FIPS202
 *         implementation (MLK_CONFIG_FIPS202_CAN_FAIL) reported a failure.
 */
MLK_INTERNAL_API
MLK_MUST_CHECK_RETURN_VALUE
int mlk_poly_rej_uniform(mlk_poly *entry, uint8_t seed[MLKEM_SYMBYTES + 2])
__contract__(
  requires(memory_no_alias(entry, sizeof(mlk_poly)))
  requires(memory_no_alias(seed, MLKEM_SYMBYTES + 2))
  assigns(memory_slice(entry, sizeof(mlk_poly)))
  ensures(return_value == 0 || return_value == MLK_ERR_FIPS202_FAIL)
  ensures(return_value == 0 ==> array_bound(entry->coeffs, 0, MLKEM_N, 0, MLKEM_Q)));

#endif /* !MLK_SAMPLING_H */
