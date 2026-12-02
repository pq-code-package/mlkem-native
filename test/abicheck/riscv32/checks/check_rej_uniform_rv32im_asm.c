/*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT
 */

/*
 * WARNING: This file is auto-generated from scripts/autogen
 *          in the mlkem-native repository.
 *          Do not modify it directly.
 */

#include <stdio.h>

#include "../abicheck_riscv32.h"
#include "../checks_riscv32_all.h"

#if defined(MLK_SYS_RISCV32) && defined(MLK_SYS_RISCV32_M)

#include "../../../notrandombytes/notrandombytes.h"

typedef struct riscv32_register_state reg_state;

unsigned mlk_rej_uniform_rv32im_asm(int16_t r[256], const uint8_t *buf,
                                    unsigned buflen);

int check_rej_uniform_rv32im_asm(void)
{
  int test_iter;
  reg_state input_state, output_state;
  int violations;
  MLK_ALIGN uint8_t buf_a0[512]; /* Output coefficients */
  MLK_ALIGN uint8_t buf_a1[504]; /* Uniform random bytes, 4-byte aligned */

  for (test_iter = 0; test_iter < MLK_ABICHECK_NUM_TESTS; test_iter++)
  {
    /* Initialize random register state */
    init_riscv32_register_state(&input_state);

    randombytes(buf_a0, 512);
    randombytes(buf_a1, 504);

    /* Set up register state for function arguments */
    input_state.gpr[10] = (uint32_t)buf_a0;
    input_state.gpr[11] = (uint32_t)buf_a1;
    input_state.gpr[12] = 504;

    /* Call function through ABI test stub */
    call_stub_riscv32(&input_state, &output_state,
                      (void (*)(void))mlk_rej_uniform_rv32im_asm);

    /* Check ABI compliance */
    violations = check_riscv32_ilp32_compliance(&input_state, &output_state,
                                                MLK_ABICHECK_VERBOSE);
    if (violations > 0)
    {
      fprintf(stderr,
              "ABI test FAILED for rej_uniform_rv32im_asm (iteration %d): %d "
              "violations\n",
              test_iter + 1, violations);
      return MLK_ABICHECK_FAILED;
    }
  }

  return MLK_ABICHECK_PASSED;
}

#endif /* MLK_SYS_RISCV32 && MLK_SYS_RISCV32_M */
