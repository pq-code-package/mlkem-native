# Copyright (c) The mlkem-native project authors
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

include ../Makefile_params.common

HARNESS_ENTRY = harness
HARNESS_FILE = indcpa_keypair_derand_harness

# This should be a unique identifier for this proof, and will appear on the
# Litani dashboard. It can be human-readable and contain spaces if you wish.
PROOF_UID = mlk_indcpa_keypair_derand

DEFINES +=
INCLUDES +=

REMOVE_FUNCTION_BODY +=
UNWINDSET +=

PROOF_SOURCES += $(PROOFDIR)/$(HARNESS_FILE).c
PROJECT_SOURCES += $(SRCDIR)/mlkem/src/indcpa.c

CHECK_FUNCTION_CONTRACTS=mlk_indcpa_keypair_derand
USE_FUNCTION_CONTRACTS = mlk_zeroize
USE_FUNCTION_CONTRACTS += mlk_sha3_512
USE_FUNCTION_CONTRACTS += mlk_gen_matrix
USE_FUNCTION_CONTRACTS += mlk_keypair_getnoise_eta1
USE_FUNCTION_CONTRACTS += mlk_polyvec_ntt
USE_FUNCTION_CONTRACTS += mlk_polyvec_mulcache_compute
USE_FUNCTION_CONTRACTS += mlk_matvec_mul
USE_FUNCTION_CONTRACTS += mlk_polyvec_tomont
USE_FUNCTION_CONTRACTS += mlk_polyvec_add
USE_FUNCTION_CONTRACTS += mlk_polyvec_reduce
USE_FUNCTION_CONTRACTS += mlk_polyvec_tobytes
APPLY_LOOP_CONTRACTS=on
USE_DYNAMIC_FRAMES=1

# Supported CBMC configurations
CBMC_SUPPORTED_CONFIGS = \
  LP64:z3 \
  LP64:cadical
# The ML-KEM-1024 ILP32 proof is too slow for CI.
ifneq ($(MLKEM_K),4)
CBMC_SUPPORTED_CONFIGS += ILP32:cadical
endif
CBMC_DEFAULT_CONFIG = LP64:z3

FUNCTION_NAME = mlk_indcpa_keypair_derand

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
