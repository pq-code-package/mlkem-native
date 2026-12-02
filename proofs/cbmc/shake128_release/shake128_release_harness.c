// Copyright (c) The mlkem-native project authors
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: MIT-0

#include <fips202.h>

void harness(void)
{
  mlk_shake128ctx *state;
  int r;
  r = mlk_shake128_release(state);
}
