// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

#include <indcpa.h>

void harness(void)
{
  mlk_polymat *at;
  uint8_t *h;
  const uint8_t *pk;
  int r;
  r = mlk_gen_matrix_hash_pk(
      at, h, pk, NULL /* context will be dropped by preprocessor */);
}
