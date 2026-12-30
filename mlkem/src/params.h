/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */
#ifndef MLK_PARAMS_H
#define MLK_PARAMS_H

#if !defined(MLK_CONFIG_PARAMETER_SET)
#error MLK_CONFIG_PARAMETER_SET is not defined
#endif

#if MLK_CONFIG_PARAMETER_SET == 512
#define MLKEM_K 2
#elif MLK_CONFIG_PARAMETER_SET == 768
#define MLKEM_K 3
#elif MLK_CONFIG_PARAMETER_SET == 1024
#define MLKEM_K 4
#else
#error Invalid value for MLK_CONFIG_PARAMETER_SET. Must be 512, 768, or 1024.
#endif

#define MLKEM_N 256
#define MLKEM_Q 3329
#define MLKEM_Q_HALF ((MLKEM_Q + 1) / 2) /* 1665 */
#define MLKEM_UINT12_LIMIT 4096

#define MLKEM_SYMBYTES 32 /* size in bytes of hashes, and seeds */
#define MLKEM_SSBYTES 32  /* size in bytes of shared key */

#define MLKEM_POLYBYTES 384
#define MLKEM_POLYVECBYTES (MLKEM_K * MLKEM_POLYBYTES)

#define MLKEM_POLYCOMPRESSEDBYTES_D4 128
#define MLKEM_POLYCOMPRESSEDBYTES_D5 160
#define MLKEM_POLYCOMPRESSEDBYTES_D10 320
#define MLKEM_POLYCOMPRESSEDBYTES_D11 352

#if MLKEM_K == 2
#define MLKEM_ETA1 3
#define MLKEM_DU 10
#define MLKEM_DV 4
#define MLKEM_POLYCOMPRESSEDBYTES_DV MLKEM_POLYCOMPRESSEDBYTES_D4
#define MLKEM_POLYCOMPRESSEDBYTES_DU MLKEM_POLYCOMPRESSEDBYTES_D10
#define MLKEM_POLYVECCOMPRESSEDBYTES_DU (MLKEM_K * MLKEM_POLYCOMPRESSEDBYTES_DU)
#elif MLKEM_K == 3
#define MLKEM_ETA1 2
#define MLKEM_DU 10
#define MLKEM_DV 4
#define MLKEM_POLYCOMPRESSEDBYTES_DV MLKEM_POLYCOMPRESSEDBYTES_D4
#define MLKEM_POLYCOMPRESSEDBYTES_DU MLKEM_POLYCOMPRESSEDBYTES_D10
#define MLKEM_POLYVECCOMPRESSEDBYTES_DU (MLKEM_K * MLKEM_POLYCOMPRESSEDBYTES_DU)
#elif MLKEM_K == 4
#define MLKEM_ETA1 2
#define MLKEM_DU 11
#define MLKEM_DV 5
#define MLKEM_POLYCOMPRESSEDBYTES_DV MLKEM_POLYCOMPRESSEDBYTES_D5
#define MLKEM_POLYCOMPRESSEDBYTES_DU MLKEM_POLYCOMPRESSEDBYTES_D11
#define MLKEM_POLYVECCOMPRESSEDBYTES_DU (MLKEM_K * MLKEM_POLYCOMPRESSEDBYTES_DU)
#endif /* MLKEM_K == 4 */

#define MLKEM_ETA2 2

#define MLKEM_INDCPA_MSGBYTES (MLKEM_SYMBYTES)
#define MLKEM_INDCPA_PUBLICKEYBYTES (MLKEM_POLYVECBYTES + MLKEM_SYMBYTES)
#define MLKEM_INDCPA_SECRETKEYBYTES (MLKEM_POLYVECBYTES)
#define MLKEM_INDCPA_BYTES \
  (MLKEM_POLYVECCOMPRESSEDBYTES_DU + MLKEM_POLYCOMPRESSEDBYTES_DV)

#define MLKEM_INDCCA_PUBLICKEYBYTES (MLKEM_INDCPA_PUBLICKEYBYTES)

/* Layout of the packed secret key
 *  sk[MLKEM_INDCCA_SECRETKEYBYTES] = (indcpa_sk, pk, hpk, z)
 * where hpk = H(pk):
 *
 *   +----------------+----------------+-----------+-----------+
 *   | indcpa_sk      | pk             | hpk       | z         |
 *   +----------------+----------------+-----------+-----------+
 *   | INDCPA_        | INDCCA_        | SYMBYTES  | SYMBYTES  |
 *   | SECRETKEYBYTES | PUBLICKEYBYTES |           |           |
 *   +----------------+----------------+-----------+-----------+
 */
#define MLKEM_SK_INDCPA_SK_OFFSET 0
#define MLKEM_SK_INDCPA_SK_BYTES MLKEM_INDCPA_SECRETKEYBYTES

#define MLKEM_SK_PK_OFFSET \
  (MLKEM_SK_INDCPA_SK_OFFSET + MLKEM_SK_INDCPA_SK_BYTES)
#define MLKEM_SK_PK_BYTES MLKEM_INDCCA_PUBLICKEYBYTES

#define MLKEM_SK_HPK_OFFSET (MLKEM_SK_PK_OFFSET + MLKEM_SK_PK_BYTES)
#define MLKEM_SK_HPK_BYTES MLKEM_SYMBYTES

#define MLKEM_SK_Z_OFFSET (MLKEM_SK_HPK_OFFSET + MLKEM_SK_HPK_BYTES)
#define MLKEM_SK_Z_BYTES MLKEM_SYMBYTES

#define MLKEM_SK_END (MLKEM_SK_Z_OFFSET + MLKEM_SK_Z_BYTES)

#define MLKEM_INDCCA_SECRETKEYBYTES MLKEM_SK_END

#define MLKEM_INDCCA_CIPHERTEXTBYTES (MLKEM_INDCPA_BYTES)

/* Number of SHAKE128 blocks which are squeezed at once to sample an entry of
 * the matrix; more are only squeezed if needed. Three blocks have 336
 * candidates of 12 bits. On average, 273 of them are smaller than MLKEM_Q and
 * therefore accepted, and MLKEM_N == 256 are needed. They are not enough for
 * about one in 120 entries. */
#if !defined(MLK_GEN_MATRIX_NBLOCKS)
#define MLK_GEN_MATRIX_NBLOCKS 3
#endif

#endif /* !MLK_PARAMS_H */
