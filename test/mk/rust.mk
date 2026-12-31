# Copyright (c) The mlkem-native project authors
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

# With IMPL=rust, the C tests link to the Rust implementation in rust/, and
# no C code from mlkem/ is built. All other variables keep their meaning:
#
#   make run_func IMPL=rust OPT=1 AUTO=1
#   CFLAGS=-DMLK_CONFIG_SERIAL_FIPS202_ONLY make run_kat IMPL=rust
#
# rust/scripts/build translates CFLAGS, which holds the options and CPU
# features for the C code, to Cargo features and compiler flags.

# The Rust target, for example aarch64-unknown-linux-gnu. By default, it
# follows from CROSS_PREFIX.
RUST_TARGET ?= $(CROSS_PREFIX:%-=%)
# Cargo profile; `dev` adds overflow checks and debug assertions.
RUST_PROFILE ?= release

RUST_BUILD = python3 rust/scripts/build --build-dir $(BUILD_DIR)/cargo \
	--profile $(RUST_PROFILE) $(if $(RUST_TARGET),--target $(RUST_TARGET))

# As for C, make builds again when a source or a variable in $(CONFIG)
# changes, but not when CFLAGS, RUST_PROFILE or RUST_TARGET does: use another
# BUILD_DIR for that.
RUST_SRCS := $(shell find rust -name target -prune -o -type f -print) \
	$(wildcard mlkem/src/native/*/src/*.S mlkem/src/fips202/native/*/src/*.S) \
	$(wildcard test/configs/*.json test/configs/*.rs) test/configs/options.yml

define RUST_LEVEL
$(BUILD_DIR)/libmlkem$(1).a: $$(RUST_SRCS) $$(CONFIG)
	$(Q)echo "  CARGO   $$@"
	+$(Q)$$(RUST_BUILD) lib --level "$(1)" -o $$@ -- $$(CFLAGS)
	$(Q)$$(CHECK)
endef
$(eval $(call RUST_LEVEL,))
$(foreach level,512 768 1024,$(eval $(call RUST_LEVEL,$(level))))

# The unit tests of the Rust code take the place of test/src/test_unit.c.
define RUST_UNIT
$(BUILD_DIR)/mlkem$(1)/bin/test_unit$(1): $$(RUST_SRCS) $$(CONFIG)
	$(Q)echo "  CARGO   $$@"
	+$(Q)$$(RUST_BUILD) unit --level $(1) -o $$@ -- $$(CFLAGS)
endef
$(foreach level,512 768 1024,$(eval $(call RUST_UNIT,$(level))))

# These tests call internal C functions or need a C-only configuration.
RUST_UNSUPPORTED := $(foreach test,test_alloc test_fips202_fail bench_components_mlkem, \
	$(filter %/$(test)512 %/$(test)768 %/$(test)1024,$(ALL_BINS)))
$(RUST_UNSUPPORTED): rust_unsupported
.PHONY: rust_unsupported
rust_unsupported:
	@echo "alloc, fips202_fail and bench_components do not support IMPL=rust" >&2; exit 1
