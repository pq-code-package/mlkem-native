// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

#include <fips202/keccakf1600.h>
#include <indcpa.h>
#include <symmetric.h>

#define mlk_gen_matrix_hash_pk_x4 MLK_NAMESPACE(gen_matrix_hash_pk_x4)
int mlk_gen_matrix_hash_pk_x4(
    mlk_polymat *at, uint8_t h[MLKEM_SYMBYTES],
    const uint8_t pk[MLKEM_INDCPA_PUBLICKEYBYTES],
    uint64_t (*state)[MLK_KECCAK_LANES],
    uint8_t (*buf)[MLK_ALIGN_UP(MLK_GEN_MATRIX_NBLOCKS * MLK_XOF_RATE)],
    uint8_t *padded_pk);

void harness(void)
{
  mlk_polymat *at;
  uint8_t *h;
  const uint8_t *pk;
  uint64_t (*state)[MLK_KECCAK_LANES];
  uint8_t (*buf)[MLK_ALIGN_UP(MLK_GEN_MATRIX_NBLOCKS * MLK_XOF_RATE)];
  uint8_t *padded_pk;
  int r;
  r = mlk_gen_matrix_hash_pk_x4(at, h, pk, state, buf, padded_pk);
}
