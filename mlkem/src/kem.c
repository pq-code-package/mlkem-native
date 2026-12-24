/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/* References
 * ==========
 *
 * - [FIPS140_3_IG]
 *   Implementation Guidance for FIPS 140-3 and the Cryptographic Module
 *   Validation Program
 *   National Institute of Standards and Technology
 *   https://csrc.nist.gov/projects/cryptographic-module-validation-program/fips-140-3-ig-announcements
 *
 * - [FIPS203]
 *   FIPS 203 Module-Lattice-Based Key-Encapsulation Mechanism Standard
 *   National Institute of Standards and Technology
 *   https://csrc.nist.gov/pubs/fips/203/final
 *
 * - [REF]
 *   CRYSTALS-Kyber C reference implementation
 *   Bos, Ducas, Kiltz, Lepoint, Lyubashevsky, Schanck, Schwabe, Seiler, Stehlé
 *   https://github.com/pq-crystals/kyber/tree/main/ref
 */

#include "kem.h"
#if defined(MLK_CONFIG_DECAPS_KECCAK_BATCHING) &&   \
    !defined(MLK_CONFIG_SERIAL_FIPS202_ONLY) &&     \
    !defined(MLK_CONFIG_FIPS202_CUSTOM_HEADER) &&   \
    !defined(MLK_CONFIG_FIPS202X4_CUSTOM_HEADER) && \
    !defined(MLK_CONFIG_NO_DECAPS_API) &&           \
    !defined(MLK_CONFIG_MULTILEVEL_WITH_SHARED) &&  \
    !defined(MLK_CONFIG_MULTILEVEL_NO_SHARED)
#include "fips202/keccakf1600.h"
#define MLK_DECAPS_KECCAK_BATCHING
#endif /* MLK_CONFIG_DECAPS_KECCAK_BATCHING && !MLK_CONFIG_SERIAL_FIPS202_ONLY \
          && !MLK_CONFIG_FIPS202_CUSTOM_HEADER &&                              \
          !MLK_CONFIG_FIPS202X4_CUSTOM_HEADER && !MLK_CONFIG_NO_DECAPS_API &&  \
          !MLK_CONFIG_MULTILEVEL_WITH_SHARED &&                                \
          !MLK_CONFIG_MULTILEVEL_NO_SHARED */
#include "indcpa.h"
#include "randombytes.h"
#include "symmetric.h"
#include "verify.h"

/* Parameter set namespacing
 * This is to facilitate building multiple instances
 * of mlkem-native (e.g. with varying security levels)
 * within a single compilation unit. */
#define mlk_check_pct MLK_ADD_PARAM_SET(mlk_check_pct) MLK_CONTEXT_PARAMETERS_2
#define mlk_hash_hj MLK_ADD_PARAM_SET(mlk_hash_hj) MLK_CONTEXT_PARAMETERS_4
/* End of parameter set namespacing */

#if !defined(MLK_CONFIG_NO_ENCAPS_API)
/* Reference: Not implemented in the reference implementation @[REF]. */
MLK_EXTERNAL_API
MLK_MUST_CHECK_RETURN_VALUE
int mlk_kem_check_pk(const uint8_t pk[MLKEM_INDCCA_PUBLICKEYBYTES],
                     MLK_CONFIG_CONTEXT_PARAMETER_TYPE context)
{
  int ret = 0;
  MLK_ALLOC(p, mlk_polyvec, 1, context);
  MLK_ALLOC(p_reencoded, uint8_t, MLKEM_POLYVECBYTES, context);

  if (p == NULL || p_reencoded == NULL)
  {
    ret = MLK_ERR_OUT_OF_MEMORY;
    goto cleanup;
  }

  mlk_polyvec_frombytes(p, pk);
  mlk_polyvec_reduce(p);
  mlk_polyvec_tobytes(p_reencoded, p);

  /* We use a constant-time memcmp here to avoid having to
   * declassify the PK before the PCT has succeeded. */
  ret = mlk_ct_memcmp(pk, p_reencoded, MLKEM_POLYVECBYTES) ? MLK_ERR_INVALID_PK
                                                           : 0;

cleanup:
  /* Specification: Partially implements
   * @[FIPS203, Section 3.3, Destruction of intermediate values] */
  MLK_FREE(p_reencoded, uint8_t, MLKEM_POLYVECBYTES, context);
  MLK_FREE(p, mlk_polyvec, 1, context);
  return ret;
}
#endif /* !MLK_CONFIG_NO_ENCAPS_API */


#if !defined(MLK_CONFIG_NO_DECAPS_API)
/* Reference: Not implemented in the reference implementation @[REF]. */
MLK_EXTERNAL_API
MLK_MUST_CHECK_RETURN_VALUE
int mlk_kem_check_sk(const uint8_t sk[MLKEM_INDCCA_SECRETKEYBYTES],
                     MLK_CONFIG_CONTEXT_PARAMETER_TYPE context)
{
  int ret = 0;
  MLK_ALLOC(test, uint8_t, MLKEM_SYMBYTES, context);

  if (test == NULL)
  {
    ret = MLK_ERR_OUT_OF_MEMORY;
    goto cleanup;
  }

  /*
   * The parts of `sk` being hashed and compared here are public, so
   * no public information is leaked through the runtime or the return value
   * of this function.
   */

  /* Declassify the public part of the secret key */
  MLK_CT_TESTING_DECLASSIFY(sk + MLKEM_INDCPA_SECRETKEYBYTES,
                            MLKEM_INDCCA_PUBLICKEYBYTES);
  MLK_CT_TESTING_DECLASSIFY(
      sk + MLKEM_INDCCA_SECRETKEYBYTES - 2 * MLKEM_SYMBYTES, MLKEM_SYMBYTES);

  MLK_CHECK(mlk_hash_h(test, sk + MLKEM_INDCPA_SECRETKEYBYTES,
                       MLKEM_INDCCA_PUBLICKEYBYTES));
  /* This doesn't have to be a constant-time memcmp, but it's the only place
   * in the library where a normal memcmp would be used otherwise, so for sake
   * of minimizing stdlib dependency, we use our constant-time one anyway. */
  ret = mlk_ct_memcmp(sk + MLKEM_INDCCA_SECRETKEYBYTES - 2 * MLKEM_SYMBYTES,
                      test, MLKEM_SYMBYTES)
            ? MLK_ERR_INVALID_SK
            : 0;

cleanup:
  /* Specification: Partially implements
   * @[FIPS203, Section 3.3, Destruction of intermediate values] */
  MLK_FREE(test, uint8_t, MLKEM_SYMBYTES, context);
  return ret;
}
#endif /* !MLK_CONFIG_NO_DECAPS_API */

#if !defined(MLK_CONFIG_NO_KEYPAIR_API)
MLK_MUST_CHECK_RETURN_VALUE
static int mlk_check_pct(uint8_t const pk[MLKEM_INDCCA_PUBLICKEYBYTES],
                         uint8_t const sk[MLKEM_INDCCA_SECRETKEYBYTES],
                         MLK_CONFIG_CONTEXT_PARAMETER_TYPE context)
__contract__(
  requires(memory_no_alias(pk, MLKEM_INDCCA_PUBLICKEYBYTES))
  requires(memory_no_alias(sk, MLKEM_INDCCA_SECRETKEYBYTES))
  ensures(return_value == 0 || return_value == MLK_ERR_OUT_OF_MEMORY ||
          return_value == MLK_ERR_RNG_FAIL ||
          return_value == MLK_ERR_PCT_FAIL ||
          return_value == MLK_ERR_FIPS202_FAIL)
);

#if defined(MLK_CONFIG_KEYGEN_PCT)
/* Specification:
 * Partially implements 'Pairwise Consistency Test' @[FIPS140_3_IG, p.87] and
 * @[FIPS203, Section 7.1, Pairwise Consistency]. */

/* Reference: Not implemented in the reference implementation @[REF].
 *
 * @retval 0                     Success.
 * @retval MLK_ERR_OUT_OF_MEMORY MLK_CONFIG_CUSTOM_ALLOC_FREE was used and
 *                               MLK_CUSTOM_ALLOC returned NULL.
 * @retval MLK_ERR_RNG_FAIL      Random number generation failed.
 * @retval MLK_ERR_PCT_FAIL      The consistency check failed.
 * @retval MLK_ERR_FIPS202_FAIL  MLK_CONFIG_FIPS202_CAN_FAIL was used and
 *                               the custom FIPS202 implementation
 *                               reported a failure. */
MLK_MUST_CHECK_RETURN_VALUE
static int mlk_check_pct(uint8_t const pk[MLKEM_INDCCA_PUBLICKEYBYTES],
                         uint8_t const sk[MLKEM_INDCCA_SECRETKEYBYTES],
                         MLK_CONFIG_CONTEXT_PARAMETER_TYPE context)
{
  int ret = 0;
  MLK_ALLOC(ct, uint8_t, MLKEM_INDCCA_CIPHERTEXTBYTES, context);
  MLK_ALLOC(ss_enc, uint8_t, MLKEM_SSBYTES, context);
  MLK_ALLOC(ss_dec, uint8_t, MLKEM_SSBYTES, context);

  if (ct == NULL || ss_enc == NULL || ss_dec == NULL)
  {
    ret = MLK_ERR_OUT_OF_MEMORY;
    goto cleanup;
  }

  MLK_CHECK(mlk_kem_enc(ct, ss_enc, pk, context));

  MLK_CHECK(mlk_kem_dec(ss_dec, ct, sk, context));

#if defined(MLK_CONFIG_KEYGEN_PCT_BREAKAGE_TEST)
  /* Deliberately break PCT for testing purposes */
  if (mlk_break_pct())
  {
    ss_enc[0] ^= 0xFF;
  }
#endif /* MLK_CONFIG_KEYGEN_PCT_BREAKAGE_TEST */

  ret = mlk_ct_memcmp(ss_enc, ss_dec, MLKEM_SSBYTES);
  /* The result of the PCT is public. */
  MLK_CT_TESTING_DECLASSIFY(&ret, sizeof(ret));

  if (ret != 0)
  {
    ret = MLK_ERR_PCT_FAIL;
  }

cleanup:

  /* Specification: Partially implements
   * @[FIPS203, Section 3.3, Destruction of intermediate values] */
  MLK_FREE(ss_dec, uint8_t, MLKEM_SSBYTES, context);
  MLK_FREE(ss_enc, uint8_t, MLKEM_SSBYTES, context);
  MLK_FREE(ct, uint8_t, MLKEM_INDCCA_CIPHERTEXTBYTES, context);

  /* The key pair being tested was just generated by this library, so a key
   * check rejecting it hints at a faulty implementation rather than at bad
   * input. Report it as a PCT failure. */
  if (ret == MLK_ERR_INVALID_PK || ret == MLK_ERR_INVALID_SK)
  {
    ret = MLK_ERR_PCT_FAIL;
  }

  /* Other error codes, e.g. platform failures like out of memory or
   * randomness failure, are passed on unmodified. */

  return ret;
}
#else  /* MLK_CONFIG_KEYGEN_PCT */
MLK_MUST_CHECK_RETURN_VALUE
static int mlk_check_pct(uint8_t const pk[MLKEM_INDCCA_PUBLICKEYBYTES],
                         uint8_t const sk[MLKEM_INDCCA_SECRETKEYBYTES],
                         MLK_CONFIG_CONTEXT_PARAMETER_TYPE context)
{
  /* Skip PCT */
  ((void)pk);
  ((void)sk);
  MLK_CONTEXT_UNUSED(context);
  return 0;
}
#endif /* !MLK_CONFIG_KEYGEN_PCT */

/* Reference: `crypto_kem_keypair_derand()` in the reference implementation
 *            @[REF].
 *            - We optionally include PCT which is not present in
 *              the reference code. */
MLK_EXTERNAL_API
MLK_MUST_CHECK_RETURN_VALUE
int mlk_kem_keypair_derand(uint8_t pk[MLKEM_INDCCA_PUBLICKEYBYTES],
                           uint8_t sk[MLKEM_INDCCA_SECRETKEYBYTES],
                           const uint8_t coins[2 * MLKEM_SYMBYTES],
                           MLK_CONFIG_CONTEXT_PARAMETER_TYPE context)
{
  int ret;

  MLK_CHECK(mlk_indcpa_keypair_derand(pk, sk, coins, context));

  mlk_memcpy(sk + MLKEM_INDCPA_SECRETKEYBYTES, pk, MLKEM_INDCCA_PUBLICKEYBYTES);
  MLK_CHECK(mlk_hash_h(sk + MLKEM_INDCCA_SECRETKEYBYTES - 2 * MLKEM_SYMBYTES,
                       pk, MLKEM_INDCCA_PUBLICKEYBYTES));
  /* Value z for pseudo-random output on reject */
  mlk_memcpy(sk + MLKEM_INDCCA_SECRETKEYBYTES - MLKEM_SYMBYTES,
             coins + MLKEM_SYMBYTES, MLKEM_SYMBYTES);

  /* Declassify public key */
  MLK_CT_TESTING_DECLASSIFY(pk, MLKEM_INDCCA_PUBLICKEYBYTES);

  /* Pairwise Consistency Test (PCT) @[FIPS140_3_IG, p.87] */
  MLK_CHECK(mlk_check_pct(pk, sk, context));

cleanup:
  if (ret != 0)
  {
    mlk_zeroize(pk, MLKEM_INDCCA_PUBLICKEYBYTES);
    mlk_zeroize(sk, MLKEM_INDCCA_SECRETKEYBYTES);
  }

  return ret;
}

#if !defined(MLK_CONFIG_NO_RANDOMIZED_API)
/* Reference: `crypto_kem_keypair()` in the reference implementation @[REF]
 *            - We zeroize the stack buffer */
MLK_EXTERNAL_API
int mlk_kem_keypair(uint8_t pk[MLKEM_INDCCA_PUBLICKEYBYTES],
                    uint8_t sk[MLKEM_INDCCA_SECRETKEYBYTES],
                    MLK_CONFIG_CONTEXT_PARAMETER_TYPE context)
{
  int ret = 0;
  MLK_ALLOC(coins, uint8_t, 2 * MLKEM_SYMBYTES, context);

  if (coins == NULL)
  {
    ret = MLK_ERR_OUT_OF_MEMORY;
    goto cleanup;
  }

  /* Acquire necessary randomness, and mark it as secret. */
  if (mlk_randombytes(coins, 2 * MLKEM_SYMBYTES) != 0)
  {
    ret = MLK_ERR_RNG_FAIL;
    goto cleanup;
  }

  MLK_CT_TESTING_SECRET(coins, 2 * MLKEM_SYMBYTES);

  ret = mlk_kem_keypair_derand(pk, sk, coins, context);

cleanup:
  /* Specification: Partially implements
   * @[FIPS203, Section 3.3, Destruction of intermediate values] */
  MLK_FREE(coins, uint8_t, 2 * MLKEM_SYMBYTES, context);
  return ret;
}
#endif /* !MLK_CONFIG_NO_RANDOMIZED_API */
#endif /* !MLK_CONFIG_NO_KEYPAIR_API */

#if !defined(MLK_CONFIG_NO_ENCAPS_API)
/* Reference: `crypto_kem_enc_derand()` in the reference implementation @[REF]
 *            - We include public key check
 *            - We include stack buffer zeroization */
MLK_EXTERNAL_API
int mlk_kem_enc_derand(uint8_t ct[MLKEM_INDCCA_CIPHERTEXTBYTES],
                       uint8_t ss[MLKEM_SSBYTES],
                       const uint8_t pk[MLKEM_INDCCA_PUBLICKEYBYTES],
                       const uint8_t coins[MLKEM_SYMBYTES],
                       MLK_CONFIG_CONTEXT_PARAMETER_TYPE context)
{
  int ret = 0;
  MLK_ALLOC(buf, uint8_t, 2 * MLKEM_SYMBYTES, context);
  MLK_ALLOC(kr, uint8_t, 2 * MLKEM_SYMBYTES, context);

  if (buf == NULL || kr == NULL)
  {
    ret = MLK_ERR_OUT_OF_MEMORY;
    goto cleanup;
  }

  /* Specification: Implements @[FIPS203, Section 7.2, Modulus check] */
  MLK_CHECK(mlk_kem_check_pk(pk, context));

  mlk_memcpy(buf, coins, MLKEM_SYMBYTES);

  /* Multitarget countermeasure for coins + contributory KEM */
  MLK_CHECK(mlk_hash_h(buf + MLKEM_SYMBYTES, pk, MLKEM_INDCCA_PUBLICKEYBYTES));
  MLK_CHECK(mlk_hash_g(kr, buf, 2 * MLKEM_SYMBYTES));

  /* coins are in kr+MLKEM_SYMBYTES */
  MLK_CHECK(mlk_indcpa_enc(ct, buf, pk, kr + MLKEM_SYMBYTES, context));

  mlk_memcpy(ss, kr, MLKEM_SYMBYTES);

cleanup:
  /* Specification: Partially implements
   * @[FIPS203, Section 3.3, Destruction of intermediate values] */
  MLK_FREE(kr, uint8_t, 2 * MLKEM_SYMBYTES, context);
  MLK_FREE(buf, uint8_t, 2 * MLKEM_SYMBYTES, context);
  return ret;
}

#if !defined(MLK_CONFIG_NO_RANDOMIZED_API)
/* Reference: `crypto_kem_enc()` in the reference implementation @[REF]
 *            - We include stack buffer zeroization */
MLK_EXTERNAL_API
int mlk_kem_enc(uint8_t ct[MLKEM_INDCCA_CIPHERTEXTBYTES],
                uint8_t ss[MLKEM_SSBYTES],
                const uint8_t pk[MLKEM_INDCCA_PUBLICKEYBYTES],
                MLK_CONFIG_CONTEXT_PARAMETER_TYPE context)
{
  int ret = 0;
  MLK_ALLOC(coins, uint8_t, MLKEM_SYMBYTES, context);

  if (coins == NULL)
  {
    ret = MLK_ERR_OUT_OF_MEMORY;
    goto cleanup;
  }

  if (mlk_randombytes(coins, MLKEM_SYMBYTES) != 0)
  {
    ret = MLK_ERR_RNG_FAIL;
    goto cleanup;
  }

  MLK_CT_TESTING_SECRET(coins, MLKEM_SYMBYTES);

  ret = mlk_kem_enc_derand(ct, ss, pk, coins, context);

cleanup:
  /* Specification: Partially implements
   * @[FIPS203, Section 3.3, Destruction of intermediate values] */
  MLK_FREE(coins, uint8_t, MLKEM_SYMBYTES, context);
  return ret;
}
#endif /* !MLK_CONFIG_NO_RANDOMIZED_API */
#endif /* !MLK_CONFIG_NO_ENCAPS_API */

#if !defined(MLK_CONFIG_NO_DECAPS_API)
#if defined(MLK_DECAPS_KECCAK_BATCHING)
#if defined(MLK_DECAPS_MATRIX_PREFIXES)
#define MLK_HJ_STATE_BYTES (MLK_KECCAK_LANES * sizeof(uint64_t))
#define MLK_HJ_REJ_BYTES \
  (MLKEM_SYMBYTES + MLK_HJ_PREFIX_COUNT * MLK_HJ_PREFIX_BYTES)
#define mlk_hj_seed_lane MLK_ADD_PARAM_SET(mlk_hj_seed_lane)
#define mlk_hj_collect MLK_ADD_PARAM_SET(mlk_hj_collect)

/* XOR a new public matrix input into a scratch copy of a lane's old
 * logical state. XORing the result back resets that lane without depending
 * on the backend's internal state representation. */
static void mlk_hj_seed_lane(uint8_t *lane, const uint8_t *seed, unsigned entry)
{
  unsigned i;
  for (i = 0; i < MLKEM_SYMBYTES; i++)
  {
    lane[i] ^= seed[i];
  }
  lane[MLKEM_SYMBYTES] ^= (uint8_t)(entry / MLKEM_K);
  lane[MLKEM_SYMBYTES + 1] ^= (uint8_t)(entry % MLKEM_K);
  lane[MLKEM_SYMBYTES + 2] ^= 0x1f;
  lane[SHAKE128_RATE - 1] ^= 0x80;
}

/* Extract the public matrix prefixes in row-major transposed order.
 * After each prefix, recycle the spare lanes for the next two entries.
 * Scratch lanes 0/1 contain H/J state; clear them before XORing the
 * matrix-state deltas so that H/J are unchanged. */
static void mlk_hj_collect(uint64_t *state, uint8_t *prefixes, uint8_t *scratch,
                           const uint8_t *seed, unsigned perm)
{
  const unsigned wave = perm / MLK_HJ_PREFIX_NBLOCKS;
  const unsigned block = perm % MLK_HJ_PREFIX_NBLOCKS;
  const unsigned entry = wave * 2;
  const unsigned first = MLKEM_K * MLKEM_K - MLK_HJ_PREFIX_COUNT;
  const int recycle =
      block == MLK_HJ_PREFIX_NBLOCKS - 1 && entry + 2 < MLK_HJ_PREFIX_COUNT;
  uint8_t *lane0 = scratch;
  uint8_t *lane1 = scratch + MLK_HJ_STATE_BYTES;
  uint8_t *lane2 = scratch + 2 * MLK_HJ_STATE_BYTES;
  uint8_t *lane3 = scratch + 3 * MLK_HJ_STATE_BYTES;

  if (entry >= MLK_HJ_PREFIX_COUNT)
  {
    return;
  }
  mlk_keccakf1600x4_extract_bytes(state, lane0, lane1, lane2, lane3, 0,
                                  recycle ? MLK_HJ_STATE_BYTES : SHAKE128_RATE);
  mlk_memcpy(prefixes + entry * MLK_HJ_PREFIX_BYTES + block * SHAKE128_RATE,
             lane2, SHAKE128_RATE);
  if (entry + 1 < MLK_HJ_PREFIX_COUNT)
  {
    mlk_memcpy(
        prefixes + (entry + 1) * MLK_HJ_PREFIX_BYTES + block * SHAKE128_RATE,
        lane3, SHAKE128_RATE);
  }
  if (recycle)
  {
    mlk_memset(lane0, 0, 2 * MLK_HJ_STATE_BYTES);
    mlk_hj_seed_lane(lane2, seed, first + entry + 2);
    if (entry + 3 < MLK_HJ_PREFIX_COUNT)
    {
      mlk_hj_seed_lane(lane3, seed, first + entry + 3);
    }
    mlk_keccakf1600x4_xor_bytes(state, lane0, lane1, lane2, lane3, 0,
                                MLK_HJ_STATE_BYTES);
  }
}
#else /* MLK_DECAPS_MATRIX_PREFIXES */
#define MLK_HJ_REJ_BYTES MLKEM_SYMBYTES
#endif /* !MLK_DECAPS_MATRIX_PREFIXES */
/* H = SHA3-256(ek) and J = SHAKE256(z || c, 32) share a 136-byte
 * rate and equal numbers of permutations for each ML-KEM parameter set.
 * Co-schedule them in two lanes of the existing x4 backend. */
MLK_MUST_CHECK_RETURN_VALUE
static int mlk_hash_hj(
    uint8_t h[MLKEM_SYMBYTES], uint8_t j[MLK_HJ_REJ_BYTES],
    const uint8_t pk[MLKEM_INDCCA_PUBLICKEYBYTES],
    const uint8_t zjct[MLKEM_SYMBYTES + MLKEM_INDCCA_CIPHERTEXTBYTES],
    MLK_CONFIG_CONTEXT_PARAMETER_TYPE context)
{
  int ret = 0;
  unsigned i;
  const unsigned blocks = MLKEM_INDCCA_PUBLICKEYBYTES / SHA3_256_RATE;
  const unsigned hrem = MLKEM_INDCCA_PUBLICKEYBYTES % SHA3_256_RATE;
  const unsigned jrem =
      (MLKEM_SYMBYTES + MLKEM_INDCCA_CIPHERTEXTBYTES) % SHAKE256_RATE;
  MLK_ALLOC(state, uint64_t, MLK_KECCAK_LANES *MLK_KECCAK_WAY, context);
  MLK_ALLOC(pad, uint8_t, 4 * SHA3_256_RATE, context);
#if defined(MLK_DECAPS_MATRIX_PREFIXES)
  const uint8_t *seed = pk + MLKEM_INDCCA_PUBLICKEYBYTES - MLKEM_SYMBYTES;
  MLK_ALLOC(scratch, uint8_t, 4 * MLK_HJ_STATE_BYTES, context);
  if (scratch == NULL)
  {
    ret = MLK_ERR_OUT_OF_MEMORY;
    goto cleanup;
  }
#endif /* MLK_DECAPS_MATRIX_PREFIXES */

  if (state == NULL || pad == NULL)
  {
    ret = MLK_ERR_OUT_OF_MEMORY;
    goto cleanup;
  }

  mlk_assert(SHA3_256_RATE == SHAKE256_RATE);
  mlk_assert(blocks ==
             (MLKEM_SYMBYTES + MLKEM_INDCCA_CIPHERTEXTBYTES) / SHAKE256_RATE);
  mlk_memset(state, 0, MLK_KECCAK_LANES * MLK_KECCAK_WAY * sizeof(uint64_t));
  mlk_memset(pad, 0, 4 * SHA3_256_RATE);
#if defined(MLK_DECAPS_MATRIX_PREFIXES)
  mlk_assert(MLK_HJ_PREFIX_BYTES == MLK_HJ_PREFIX_NBLOCKS * SHAKE128_RATE);
  mlk_memset(scratch, 0, 4 * MLK_HJ_STATE_BYTES);
  mlk_hj_seed_lane(scratch + 2 * MLK_HJ_STATE_BYTES, seed,
                   MLKEM_K * MLKEM_K - MLK_HJ_PREFIX_COUNT);
  mlk_hj_seed_lane(scratch + 3 * MLK_HJ_STATE_BYTES, seed,
                   MLKEM_K * MLKEM_K - MLK_HJ_PREFIX_COUNT + 1);
  mlk_keccakf1600x4_xor_bytes(state, scratch, scratch + MLK_HJ_STATE_BYTES,
                              scratch + 2 * MLK_HJ_STATE_BYTES,
                              scratch + 3 * MLK_HJ_STATE_BYTES, 0,
                              MLK_HJ_STATE_BYTES);
#endif /* MLK_DECAPS_MATRIX_PREFIXES */
  for (i = 0; i < blocks; i++)
  {
    mlk_keccakf1600x4_xor_bytes(
        state, pk + i * SHA3_256_RATE, zjct + i * SHAKE256_RATE,
        pad + 2 * SHA3_256_RATE, pad + 3 * SHA3_256_RATE, 0, SHA3_256_RATE);
    mlk_keccakf1600x4_permute(state);
#if defined(MLK_DECAPS_MATRIX_PREFIXES)
    mlk_hj_collect(state, j + MLKEM_SYMBYTES, scratch, seed, i);
#endif
  }

  /* Absorb the final partial blocks with their distinct domain suffixes. */
  mlk_memcpy(pad, pk + blocks * SHA3_256_RATE, hrem);
  mlk_memcpy(pad + SHA3_256_RATE, zjct + blocks * SHAKE256_RATE, jrem);
  pad[hrem] = 0x06;
  pad[SHA3_256_RATE + jrem] = 0x1f;
  pad[SHA3_256_RATE - 1] |= 0x80;
  pad[2 * SHA3_256_RATE - 1] |= 0x80;
  mlk_keccakf1600x4_xor_bytes(state, pad, pad + SHA3_256_RATE,
                              pad + 2 * SHA3_256_RATE, pad + 3 * SHA3_256_RATE,
                              0, SHA3_256_RATE);
  mlk_keccakf1600x4_permute(state);
#if defined(MLK_DECAPS_MATRIX_PREFIXES)
  mlk_hj_collect(state, j + MLKEM_SYMBYTES, scratch, seed, blocks);
#endif
  mlk_keccakf1600x4_extract_bytes(state, h, j, pad + 2 * SHA3_256_RATE,
                                  pad + 3 * SHA3_256_RATE, 0, MLKEM_SYMBYTES);

cleanup:
#if defined(MLK_DECAPS_MATRIX_PREFIXES)
  MLK_FREE(scratch, uint8_t, 4 * MLK_HJ_STATE_BYTES, context);
#endif
  MLK_FREE(pad, uint8_t, 4 * SHA3_256_RATE, context);
  MLK_FREE(state, uint64_t, MLK_KECCAK_LANES *MLK_KECCAK_WAY, context);
  return ret;
}
#endif /* MLK_DECAPS_KECCAK_BATCHING */

/* Reference: `crypto_kem_dec()` in the reference implementation @[REF]
 *            - We include secret key check
 *            - We include stack buffer zeroization */
MLK_EXTERNAL_API
int mlk_kem_dec(uint8_t ss[MLKEM_SSBYTES],
                const uint8_t ct[MLKEM_INDCCA_CIPHERTEXTBYTES],
                const uint8_t sk[MLKEM_INDCCA_SECRETKEYBYTES],
                MLK_CONFIG_CONTEXT_PARAMETER_TYPE context)
{
  int ret = 0;
  uint8_t fail;
  const uint8_t *pk = sk + MLKEM_INDCPA_SECRETKEYBYTES;
  MLK_ALLOC(buf, uint8_t, 2 * MLKEM_SYMBYTES, context);
  MLK_ALLOC(kr, uint8_t, 2 * MLKEM_SYMBYTES, context);
  MLK_ALLOC(tmp, uint8_t, MLKEM_SYMBYTES + MLKEM_INDCCA_CIPHERTEXTBYTES,
            context);
#if defined(MLK_DECAPS_KECCAK_BATCHING)
  /* First MLKEM_SYMBYTES: secret rejection key. Any remaining bytes
   * hold public matrix prefixes; the entire buffer is zeroized on exit. */
  MLK_ALLOC(rej, uint8_t, MLK_HJ_REJ_BYTES, context);
#if defined(MLK_DECAPS_MATRIX_PREFIXES)
  mlk_hj_inputs inputs;
#endif
#endif /* MLK_DECAPS_KECCAK_BATCHING */

  if (buf == NULL || kr == NULL || tmp == NULL)
  {
    ret = MLK_ERR_OUT_OF_MEMORY;
    goto cleanup;
  }

#if defined(MLK_DECAPS_KECCAK_BATCHING)
  if (rej == NULL)
  {
    ret = MLK_ERR_OUT_OF_MEMORY;
    goto cleanup;
  }
  /* As in mlk_kem_check_sk(), these fields of the decapsulation key
   * are public. Declassify before computing the hash/check. */
  MLK_CT_TESTING_DECLASSIFY(pk, MLKEM_INDCCA_PUBLICKEYBYTES);
  MLK_CT_TESTING_DECLASSIFY(
      sk + MLKEM_INDCCA_SECRETKEYBYTES - 2 * MLKEM_SYMBYTES, MLKEM_SYMBYTES);
  mlk_memcpy(tmp, sk + MLKEM_INDCCA_SECRETKEYBYTES - MLKEM_SYMBYTES,
             MLKEM_SYMBYTES);
  mlk_memcpy(tmp + MLKEM_SYMBYTES, ct, MLKEM_INDCCA_CIPHERTEXTBYTES);
  MLK_CHECK(mlk_hash_hj(buf, rej, pk, tmp, context));

  /* Specification: Implements @[FIPS203, Section 7.3, Hash check] */
  if (mlk_ct_memcmp(sk + MLKEM_INDCCA_SECRETKEYBYTES - 2 * MLKEM_SYMBYTES, buf,
                    MLKEM_SYMBYTES))
  {
    ret = MLK_ERR_INVALID_SK;
    goto cleanup;
  }
#else  /* MLK_DECAPS_KECCAK_BATCHING */
  /* Specification: Implements @[FIPS203, Section 7.3, Hash check] */
  MLK_CHECK(mlk_kem_check_sk(sk, context));
#endif /* !MLK_DECAPS_KECCAK_BATCHING */

  MLK_CHECK(mlk_indcpa_dec(buf, ct, sk, context));

  /* Multitarget countermeasure for coins + contributory KEM */
  mlk_memcpy(buf + MLKEM_SYMBYTES,
             sk + MLKEM_INDCCA_SECRETKEYBYTES - 2 * MLKEM_SYMBYTES,
             MLKEM_SYMBYTES);
  MLK_CHECK(mlk_hash_g(kr, buf, 2 * MLKEM_SYMBYTES));

  /* Recompute and compare ciphertext */
  /* coins are in kr+MLKEM_SYMBYTES */
#if defined(MLK_DECAPS_MATRIX_PREFIXES)
  inputs.coins = kr + MLKEM_SYMBYTES;
  inputs.prefixes = rej + MLKEM_SYMBYTES;
  MLK_CHECK(mlk_indcpa_enc_with_prefix(tmp, buf, pk, &inputs, context));
#else
  MLK_CHECK(mlk_indcpa_enc(tmp, buf, pk, kr + MLKEM_SYMBYTES, context));
#endif

  fail = mlk_ct_memcmp(ct, tmp, MLKEM_INDCCA_CIPHERTEXTBYTES);

#if defined(MLK_DECAPS_KECCAK_BATCHING)
  mlk_memcpy(buf, rej, MLKEM_SYMBYTES);
#else
  /* Compute rejection key */
  mlk_memcpy(tmp, sk + MLKEM_INDCCA_SECRETKEYBYTES - MLKEM_SYMBYTES,
             MLKEM_SYMBYTES);
  mlk_memcpy(tmp + MLKEM_SYMBYTES, ct, MLKEM_INDCCA_CIPHERTEXTBYTES);
  MLK_CHECK(
      mlk_hash_j(buf, tmp, MLKEM_SYMBYTES + MLKEM_INDCCA_CIPHERTEXTBYTES));
#endif /* !MLK_DECAPS_KECCAK_BATCHING */

  /* Replace rejection key by true key if fail is 0 */
  mlk_ct_cmov_zero(buf, kr, MLKEM_SYMBYTES, fail);

  /* Write the output buffer only once */
  mlk_memcpy(ss, buf, MLKEM_SYMBYTES);

cleanup:
  /* Specification: Partially implements
   * @[FIPS203, Section 3.3, Destruction of intermediate values] */
#if defined(MLK_DECAPS_KECCAK_BATCHING)
  MLK_FREE(rej, uint8_t, MLK_HJ_REJ_BYTES, context);
#endif
  MLK_FREE(tmp, uint8_t, MLKEM_SYMBYTES + MLKEM_INDCCA_CIPHERTEXTBYTES,
           context);
  MLK_FREE(kr, uint8_t, 2 * MLKEM_SYMBYTES, context);
  MLK_FREE(buf, uint8_t, 2 * MLKEM_SYMBYTES, context);

  return ret;
}
#endif /* !MLK_CONFIG_NO_DECAPS_API */

/* To facilitate single-compilation-unit (SCU) builds, undefine all macros.
 * Don't modify by hand -- this is auto-generated by scripts/autogen. */
#undef MLK_DECAPS_KECCAK_BATCHING
#undef mlk_check_pct
#undef mlk_hash_hj
#undef MLK_HJ_STATE_BYTES
#undef MLK_HJ_REJ_BYTES
#undef mlk_hj_seed_lane
#undef mlk_hj_collect
#undef MLK_HJ_REJ_BYTES
