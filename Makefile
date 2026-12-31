# Copyright (c) The mlkem-native project authors
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

.PHONY: func kat acvp wycheproof stack alloc rng_fail fips202_fail \
	func_512 kat_512 acvp_512 wycheproof_512 stack_512 alloc_512 rng_fail_512 fips202_fail_512 \
	func_768 kat_768 acvp_768 wycheproof_768 stack_768 alloc_768 rng_fail_768 fips202_fail_768 \
	func_1024 kat_1024 acvp_1024 wycheproof_1024 stack_1024 alloc_1024 rng_fail_1024 fips202_fail_1024 \
	run_func run_kat run_acvp run_wycheproof run_stack run_alloc run_rng_fail run_fips202_fail \
	run_func_512 run_kat_512 run_stack_512 run_alloc_512 run_rng_fail_512 run_fips202_fail_512 \
	run_func_768 run_kat_768 run_stack_768 run_alloc_768 run_rng_fail_768 run_fips202_fail_768 \
	run_func_1024 run_kat_1024 run_stack_1024 run_alloc_1024 run_rng_fail_1024 run_fips202_fail_1024 \
	bench_512 bench_768 bench_1024 bench \
	run_bench_512 run_bench_768 run_bench_1024 run_bench \
	bench_components_512 bench_components_768 bench_components_1024 bench_components \
	run_bench_components_512 run_bench_components_768 run_bench_components_1024 run_bench_components \
	build test all unit lib \
	clean quickcheck check-defined-CYCLES \
	size_512 size_768 size_1024 size \
	run_size_512 run_size_768 run_size_1024 run_size \
	host_info abicheck run_abicheck

SHELL := /usr/bin/env bash
.DEFAULT_GOAL := build

all: build

# Extra Makefile to include, e.g., for baremetal targets
ifneq ($(EXTRA_MAKEFILE),)
include $(EXTRA_MAKEFILE)
endif

W := $(EXEC_WRAPPER)

# Implementation to test: c (mlkem/) or rust (rust/, see test/mk/rust.mk)
IMPL ?= c
ifeq ($(IMPL),c)
BUILD_DIR ?= test/build
else ifeq ($(IMPL),rust)
BUILD_DIR ?= test/build/rust
else
$(error IMPL must be c or rust)
endif

# Skip includes for clean target
ifneq ($(MAKECMDGOALS),clean)
include test/mk/config.mk
include test/mk/auto.mk
include test/mk/components.mk
include test/mk/rules.mk
ifeq ($(IMPL),rust)
include test/mk/rust.mk
endif
endif

quickcheck: test

build: func kat acvp wycheproof
	$(Q)echo "  Everything builds fine!"

test: run_kat run_func run_acvp run_wycheproof run_unit run_rng_fail
ifeq ($(IMPL),c)
test: run_alloc run_fips202_fail run_abicheck
endif
test:
	$(Q)echo "  Everything checks fine!"

run_kat_512: kat_512
	$(W) $(MLKEM512_DIR)/bin/gen_KAT512 | python3 META.py --scheme 512
run_kat_768: kat_768
	$(W) $(MLKEM768_DIR)/bin/gen_KAT768 | python3 META.py --scheme 768
run_kat_1024: kat_1024
	$(W) $(MLKEM1024_DIR)/bin/gen_KAT1024 | python3 META.py --scheme 1024
run_kat: run_kat_512 run_kat_768 run_kat_1024

run_func_512: func_512
	$(W) $(MLKEM512_DIR)/bin/test_mlkem512
run_func_768: func_768
	$(W) $(MLKEM768_DIR)/bin/test_mlkem768
run_func_1024: func_1024
	$(W) $(MLKEM1024_DIR)/bin/test_mlkem1024
run_func: run_func_512 run_func_768 run_func_1024

run_unit_512: unit_512
	$(W) $(MLKEM512_DIR)/bin/test_unit512
run_unit_768: unit_768
	$(W) $(MLKEM768_DIR)/bin/test_unit768
run_unit_1024: unit_1024
	$(W) $(MLKEM1024_DIR)/bin/test_unit1024
run_unit: run_unit_512 run_unit_768 run_unit_1024

run_acvp: acvp
	EXEC_WRAPPER="$(EXEC_WRAPPER)" python3 ./test/acvp/acvp_client.py --binary "$(BUILD_DIR)/mlkem{level}/bin/acvp_mlkem{level}" $(if $(ACVP_VERSION),--version $(ACVP_VERSION)) $(if $(ACVP_JOBS),--jobs $(ACVP_JOBS))

func_512:  $(MLKEM512_DIR)/bin/test_mlkem512
	$(Q)echo "  FUNC       ML-KEM-512:   $^"
func_768:  $(MLKEM768_DIR)/bin/test_mlkem768
	$(Q)echo "  FUNC       ML-KEM-768:   $^"
func_1024: $(MLKEM1024_DIR)/bin/test_mlkem1024
	$(Q)echo "  FUNC       ML-KEM-1024:  $^"
func: func_512 func_768 func_1024

unit_512:  $(MLKEM512_DIR)/bin/test_unit512
	$(Q)echo "  UNIT       ML-KEM-512:   $^"
unit_768:  $(MLKEM768_DIR)/bin/test_unit768
	$(Q)echo "  UNIT       ML-KEM-768:   $^"
unit_1024: $(MLKEM1024_DIR)/bin/test_unit1024
	$(Q)echo "  UNIT       ML-KEM-1024:  $^"
unit: unit_512 unit_768 unit_1024

kat_512: $(MLKEM512_DIR)/bin/gen_KAT512
	$(Q)echo "  KAT        ML-KEM-512:   $^"
kat_768: $(MLKEM768_DIR)/bin/gen_KAT768
	$(Q)echo "  KAT        ML-KEM-768:   $^"
kat_1024: $(MLKEM1024_DIR)/bin/gen_KAT1024
	$(Q)echo "  KAT        ML-KEM-1024:  $^"
kat: kat_512 kat_768 kat_1024

acvp_512:  $(MLKEM512_DIR)/bin/acvp_mlkem512
	$(Q)echo "  ACVP       ML-KEM-512:   $^"
acvp_768:  $(MLKEM768_DIR)/bin/acvp_mlkem768
	$(Q)echo "  ACVP       ML-KEM-768:   $^"
acvp_1024: $(MLKEM1024_DIR)/bin/acvp_mlkem1024
	$(Q)echo "  ACVP       ML-KEM-1024:  $^"
acvp: acvp_512 acvp_768 acvp_1024

wycheproof_512:  $(MLKEM512_DIR)/bin/wycheproof_mlkem512
	$(Q)echo "  WYCHEPROOF ML-KEM-512:   $^"
wycheproof_768:  $(MLKEM768_DIR)/bin/wycheproof_mlkem768
	$(Q)echo "  WYCHEPROOF ML-KEM-768:   $^"
wycheproof_1024: $(MLKEM1024_DIR)/bin/wycheproof_mlkem1024
	$(Q)echo "  WYCHEPROOF ML-KEM-1024:  $^"
wycheproof: wycheproof_512 wycheproof_768 wycheproof_1024

run_wycheproof: wycheproof
	EXEC_WRAPPER="$(EXEC_WRAPPER)" python3 ./test/wycheproof/wycheproof_client.py --binary "$(BUILD_DIR)/mlkem{level}/bin/wycheproof_mlkem{level}"

ifeq ($(HOST_PLATFORM),Linux-aarch64)
# valgrind does not work with the AArch64 SHA3 extension
# Use armv8-a as the target architecture, overwriting a
# potential earlier addition of armv8.4-a+sha3.
$(MLKEM512_DIR)/bin/test_stack512:   CFLAGS += -march=armv8-a
$(MLKEM768_DIR)/bin/test_stack768:   CFLAGS += -march=armv8-a
$(MLKEM1024_DIR)/bin/test_stack1024: CFLAGS += -march=armv8-a
endif

stack_512: $(MLKEM512_DIR)/bin/test_stack512
	$(Q)echo "  STACK      ML-KEM-512:   $^"
stack_768: $(MLKEM768_DIR)/bin/test_stack768
	$(Q)echo "  STACK      ML-KEM-768:   $^"
stack_1024: $(MLKEM1024_DIR)/bin/test_stack1024
	$(Q)echo "  STACK      ML-KEM-1024:  $^"
stack: stack_512 stack_768 stack_1024

run_stack_512: stack_512
	$(Q)python3 scripts/stack $(MLKEM512_DIR)/bin/test_stack512 --build-dir $(MLKEM512_DIR) $(STACK_ANALYSIS_FLAGS)
run_stack_768: stack_768
	$(Q)python3 scripts/stack $(MLKEM768_DIR)/bin/test_stack768 --build-dir $(MLKEM768_DIR) $(STACK_ANALYSIS_FLAGS)
run_stack_1024: stack_1024
	$(Q)python3 scripts/stack $(MLKEM1024_DIR)/bin/test_stack1024 --build-dir $(MLKEM1024_DIR) $(STACK_ANALYSIS_FLAGS)
run_stack: run_stack_512 run_stack_768 run_stack_1024

alloc_512: $(MLKEM512_DIR)/bin/test_alloc512
	$(Q)echo "  ALLOC      ML-KEM-512:   $^"
alloc_768: $(MLKEM768_DIR)/bin/test_alloc768
	$(Q)echo "  ALLOC      ML-KEM-768:   $^"
alloc_1024: $(MLKEM1024_DIR)/bin/test_alloc1024
	$(Q)echo "  ALLOC      ML-KEM-1024:  $^"
alloc: alloc_512 alloc_768 alloc_1024

run_alloc_512: alloc_512
	$(W) $(MLKEM512_DIR)/bin/test_alloc512
run_alloc_768: alloc_768
	$(W) $(MLKEM768_DIR)/bin/test_alloc768
run_alloc_1024: alloc_1024
	$(W) $(MLKEM1024_DIR)/bin/test_alloc1024
run_alloc: run_alloc_512 run_alloc_768 run_alloc_1024

rng_fail_512: $(MLKEM512_DIR)/bin/test_rng_fail512
	$(Q)echo "  RNG_FAIL   ML-KEM-512:   $^"
rng_fail_768: $(MLKEM768_DIR)/bin/test_rng_fail768
	$(Q)echo "  RNG_FAIL   ML-KEM-768:   $^"
rng_fail_1024: $(MLKEM1024_DIR)/bin/test_rng_fail1024
	$(Q)echo "  RNG_FAIL   ML-KEM-1024:  $^"
rng_fail: rng_fail_512 rng_fail_768 rng_fail_1024

run_rng_fail_512: rng_fail_512
	$(W) $(MLKEM512_DIR)/bin/test_rng_fail512
run_rng_fail_768: rng_fail_768
	$(W) $(MLKEM768_DIR)/bin/test_rng_fail768
run_rng_fail_1024: rng_fail_1024
	$(W) $(MLKEM1024_DIR)/bin/test_rng_fail1024
run_rng_fail: run_rng_fail_512 run_rng_fail_768 run_rng_fail_1024

fips202_fail_512: $(MLKEM512_DIR)/bin/test_fips202_fail512
	$(Q)echo "  FIPS202_FAIL ML-KEM-512: $^"
fips202_fail_768: $(MLKEM768_DIR)/bin/test_fips202_fail768
	$(Q)echo "  FIPS202_FAIL ML-KEM-768: $^"
fips202_fail_1024: $(MLKEM1024_DIR)/bin/test_fips202_fail1024
	$(Q)echo "  FIPS202_FAIL ML-KEM-1024: $^"
fips202_fail: fips202_fail_512 fips202_fail_768 fips202_fail_1024

run_fips202_fail_512: fips202_fail_512
	$(W) $(MLKEM512_DIR)/bin/test_fips202_fail512
run_fips202_fail_768: fips202_fail_768
	$(W) $(MLKEM768_DIR)/bin/test_fips202_fail768
run_fips202_fail_1024: fips202_fail_1024
	$(W) $(MLKEM1024_DIR)/bin/test_fips202_fail1024
run_fips202_fail: run_fips202_fail_512 run_fips202_fail_768 run_fips202_fail_1024

lib: $(BUILD_DIR)/libmlkem.a $(BUILD_DIR)/libmlkem512.a $(BUILD_DIR)/libmlkem768.a $(BUILD_DIR)/libmlkem1024.a

# Enforce setting CYCLES make variable when
# building benchmarking binaries
check_defined = $(if $(value $1),, $(error $2))
check-defined-CYCLES:
	@:$(call check_defined,CYCLES,CYCLES undefined. Benchmarking requires setting one of NO PMU PERF MAC)

bench_512: check-defined-CYCLES \
	$(MLKEM512_DIR)/bin/bench_mlkem512
bench_768: check-defined-CYCLES \
	$(MLKEM768_DIR)/bin/bench_mlkem768
bench_1024: check-defined-CYCLES \
	$(MLKEM1024_DIR)/bin/bench_mlkem1024
bench: bench_512 bench_768 bench_1024

run_bench_512: bench_512
	$(W) $(MLKEM512_DIR)/bin/bench_mlkem512
run_bench_768: bench_768
	$(W) $(MLKEM768_DIR)/bin/bench_mlkem768
run_bench_1024: bench_1024
	$(W) $(MLKEM1024_DIR)/bin/bench_mlkem1024
run_bench: bench
	$(W) $(MLKEM512_DIR)/bin/bench_mlkem512
	$(W) $(MLKEM768_DIR)/bin/bench_mlkem768
	$(W) $(MLKEM1024_DIR)/bin/bench_mlkem1024

bench_components_512: check-defined-CYCLES \
	$(MLKEM512_DIR)/bin/bench_components_mlkem512
bench_components_768: check-defined-CYCLES \
	$(MLKEM768_DIR)/bin/bench_components_mlkem768
bench_components_1024: check-defined-CYCLES \
	$(MLKEM1024_DIR)/bin/bench_components_mlkem1024
bench_components: bench_components_512 bench_components_768 bench_components_1024

run_bench_components_512: bench_components_512
	$(W) $(MLKEM512_DIR)/bin/bench_components_mlkem512
run_bench_components_768: bench_components_768
	$(W) $(MLKEM768_DIR)/bin/bench_components_mlkem768
run_bench_components_1024: bench_components_1024
	$(W) $(MLKEM1024_DIR)/bin/bench_components_mlkem1024
run_bench_components: bench_components
	$(W) $(MLKEM512_DIR)/bin/bench_components_mlkem512
	$(W) $(MLKEM768_DIR)/bin/bench_components_mlkem768
	$(W) $(MLKEM1024_DIR)/bin/bench_components_mlkem1024

size_512: $(BUILD_DIR)/libmlkem512.a
size_768: $(BUILD_DIR)/libmlkem768.a
size_1024: $(BUILD_DIR)/libmlkem1024.a
size: size_512 size_768 size_1024

run_size_512: size_512
	$(Q)echo "size $(BUILD_DIR)/libmlkem512.a"
	$(Q)$(SIZE) $(BUILD_DIR)/libmlkem512.a | (read header; echo "$$header"; awk '$$5 != 0' | sort -k5 -n -r)

run_size_768: size_768
	$(Q)echo "size $(BUILD_DIR)/libmlkem768.a"
	$(Q)$(SIZE) $(BUILD_DIR)/libmlkem768.a | (read header; echo "$$header"; awk '$$5 != 0' | sort -k5 -n -r)

run_size_1024: size_1024
	$(Q)echo "size $(BUILD_DIR)/libmlkem1024.a"
	$(Q)$(SIZE) $(BUILD_DIR)/libmlkem1024.a | (read header; echo "$$header"; awk '$$5 != 0' | sort -k5 -n -r)


run_size: \
	run_size_512 \
	run_size_768 \
	run_size_1024

# OPT=0: no-op (native asm only built with OPT=1).
# Per-arch gating lives in the sources; x86_64 is also gated on
# MLK_SYSV_ABI_SUPPORTED because the call stub is hand-written SysV asm.
# Unsupported targets get an empty registry and exit success, so this builds
# and runs cleanly on every arch (e.g. riscv64) with no explicit allowlist.
ifeq ($(OPT),1)
abicheck: $(ABICHECK_DIR)/bin/abicheck

run_abicheck: abicheck
	$(W) $(ABICHECK_DIR)/bin/abicheck
else
abicheck:
run_abicheck:
endif

# Display host and compiler feature detection information
# Shows which architectural features are supported by both the compiler and host CPU
# Usage: make host_info [AUTO=0|1] [CROSS_PREFIX=...]
host_info:
	@echo "=== Host and Compiler Feature Detection ==="
	@echo "Host Platform: $(HOST_PLATFORM)"
	@echo "Target Architecture: $(ARCH)"
	@echo "Compiler: $(CC)"
	@echo "Cross Prefix: $(if $(CROSS_PREFIX),$(CROSS_PREFIX),<none>)"
	@echo "AUTO: $(AUTO)"
	@echo ""
ifeq ($(ARCH),x86_64)
	@echo "=== x86_64 Feature Support ==="
	@echo "AVX2: Host $(if $(filter 1,$(MK_HOST_SUPPORTS_AVX2)),✅,❌) Compiler $(if $(filter 1,$(MK_COMPILER_SUPPORTS_AVX2)),✅,❌)"
	@echo "SSE2: Host $(if $(filter 1,$(MK_HOST_SUPPORTS_SSE2)),✅,❌) Compiler $(if $(filter 1,$(MK_COMPILER_SUPPORTS_SSE2)),✅,❌)"
	@echo "BMI1: Host $(if $(filter 1,$(MK_HOST_SUPPORTS_BMI1)),✅,❌) Compiler $(if $(filter 1,$(MK_COMPILER_SUPPORTS_BMI1)),✅,❌)"
	@echo "BMI2: Host $(if $(filter 1,$(MK_HOST_SUPPORTS_BMI2)),✅,❌) Compiler $(if $(filter 1,$(MK_COMPILER_SUPPORTS_BMI2)),✅,❌)"
	@echo "AVX-512 (F, VL, DQ): Host $(if $(filter 1,$(MK_HOST_SUPPORTS_AVX512)),✅,❌) Compiler $(if $(filter 1,$(MK_COMPILER_SUPPORTS_AVX512)),✅,❌)"
else ifeq ($(ARCH),aarch64)
	@echo "=== AArch64 Feature Support ==="
	@echo "SHA3: Host $(if $(filter 1,$(MK_HOST_SUPPORTS_SHA3)),✅,❌) Compiler $(if $(filter 1,$(MK_COMPILER_SUPPORTS_SHA3)),✅,❌)"
else ifeq ($(ARCH),riscv64)
	@echo "=== RISC-V 64-bit Feature Support ==="
	@echo "RVV: Host $(if $(filter 1,$(MK_HOST_SUPPORTS_RVV)),✅,❌) Compiler $(if $(filter 1,$(MK_COMPILER_SUPPORTS_RVV)),✅,❌)"
else
	@echo "=== Architecture Not Supported ==="
	@echo "No specific feature detection available for $(ARCH)"
endif

EXAMPLE_DIRS := \
	examples/bring_your_own_fips202 \
	examples/bring_your_own_fips202_static \
	examples/custom_backend \
	examples/basic \
	examples/context_parameter \
	examples/basic_deterministic \
	examples/monolithic_build \
	examples/monolithic_build_native \
	examples/monolithic_build_multilevel \
	examples/monolithic_build_multilevel_native \
	examples/multilevel_build \
	examples/multilevel_build_native

EXAMPLE_CLEAN_TARGETS := $(EXAMPLE_DIRS:%=clean-%)

.PHONY: $(EXAMPLE_CLEAN_TARGETS)

$(EXAMPLE_CLEAN_TARGETS): clean-%:
	@echo "  CLEAN   $*"
	-@$(MAKE) clean -C $* >/dev/null

clean: $(EXAMPLE_CLEAN_TARGETS)
	@echo "  RM      $(BUILD_DIR)"
	-@$(RM) -rf $(BUILD_DIR)
