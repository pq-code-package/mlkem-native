// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: MIT-0

#include <fips202x4.h>

void harness(void)
{
  mlk_shake128x4ctx *state;
  int r;
  r = mlk_shake128x4_release(state);
}
