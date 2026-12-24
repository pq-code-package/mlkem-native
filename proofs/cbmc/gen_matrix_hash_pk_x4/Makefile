# Copyright (c) The mlkem-native project authors
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

include ../Makefile_params.common

HARNESS_ENTRY = harness
HARNESS_FILE = gen_matrix_hash_pk_x4_harness

# This should be a unique identifier for this proof, and will appear on the
# Litani dashboard. It can be human-readable and contain spaces if you wish.
PROOF_UID = mlk_gen_matrix_hash_pk_x4

DEFINES += -DMLK_USE_NATIVE_FIPS202_X4
INCLUDES +=

REMOVE_FUNCTION_BODY +=
UNWINDSET += mlk_gen_matrix_hash_pk_x4.0:4 mlk_gen_matrix_hash_pk_x4.1:3
UNWINDSET += mlk_gen_matrix_hash_pk_x4.2:3 mlk_gen_matrix_hash_pk_x4.3:3
UNWINDSET += mlk_gen_matrix_hash_pk_x4.5:3 mlk_gen_matrix_hash_pk_x4.6:$(MLKEM_K)
UNWINDSET += mlk_gen_matrix_hash_pk_x4.7:4

PROOF_SOURCES += $(PROOFDIR)/$(HARNESS_FILE).c
PROJECT_SOURCES += $(SRCDIR)/mlkem/src/indcpa.c
# For the contract of mlk_rej_uniform
PROJECT_SOURCES += $(SRCDIR)/mlkem/src/sampling.c

CHECK_FUNCTION_CONTRACTS=mlk_gen_matrix_hash_pk_x4
USE_FUNCTION_CONTRACTS = mlk_keccakf1600_xor_bytes
USE_FUNCTION_CONTRACTS += mlk_keccakf1600x4_permute
USE_FUNCTION_CONTRACTS += mlk_keccakf1600_extract_bytes
USE_FUNCTION_CONTRACTS += mlk_rej_uniform
USE_FUNCTION_CONTRACTS += mlk_poly_rej_uniform
USE_FUNCTION_CONTRACTS += mlk_poly_rej_uniform_x4
USE_FUNCTION_CONTRACTS += mlk_polymat_permute_bitrev_to_custom
USE_FUNCTION_CONTRACTS += mlk_zeroize
APPLY_LOOP_CONTRACTS=on
USE_DYNAMIC_FRAMES=1

# Supported CBMC configurations
CBMC_SUPPORTED_CONFIGS = \
  LP64:z3 \
  LP64:cadical \
  ILP32:z3
CBMC_DEFAULT_CONFIG = LP64:z3

FUNCTION_NAME = mlk_gen_matrix_hash_pk_x4

# If this proof is found to consume huge amounts of RAM, you can set the
# EXPENSIVE variable. With new enough versions of the proof tools, this will
# restrict the number of EXPENSIVE CBMC jobs running at once. See the
# documentation in Makefile.common under the "Job Pools" heading for details.
# EXPENSIVE = true

# This function is large enough to need...
CBMC_OBJECT_BITS = 10

# If you require access to a file-local ("static") function or object to conduct
# your proof, set the following (and do not include the original source file
# ("mlkem/src/poly.c") in PROJECT_SOURCES).
# REWRITTEN_SOURCES = $(PROOFDIR)/<__SOURCE_FILE_BASENAME__>.i
# include ../Makefile.common
# $(PROOFDIR)/<__SOURCE_FILE_BASENAME__>.i_SOURCE = $(SRCDIR)/mlkem/src/poly.c
# $(PROOFDIR)/<__SOURCE_FILE_BASENAME__>.i_FUNCTIONS = foo bar
# $(PROOFDIR)/<__SOURCE_FILE_BASENAME__>.i_OBJECTS = baz
# Care is required with variables on the left-hand side: REWRITTEN_SOURCES must
# be set before including Makefile.common, but any use of variables on the
# left-hand side requires those variables to be defined. Hence, _SOURCE,
# _FUNCTIONS, _OBJECTS is set after including Makefile.common.

include ../Makefile.common
