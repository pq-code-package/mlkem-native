[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Rust binding scripts

Test scripts for the Rust bindings. Both are POSIX shell scripts and can be
run from any directory. Build output goes below `rust-bind/target/`.

| Script | Purpose | CI job |
| --- | --- | --- |
| `check-configs` | Tests each parameter set, each operation alone, and the backend options; runs each example in `examples/`; checks that the multilevel archive exports namespaced symbols only and does not need `randombytes`. | Cargo |
| `check-native SYMBOL-PATTERN [CPU-FLAG...]` | Builds the native backend for the host, checks that a symbol matching the pattern was linked, and runs the tests in debug and release builds. Target features come from `RUSTFLAGS`. Skips if the CPU lacks a flag. | Native backends |
