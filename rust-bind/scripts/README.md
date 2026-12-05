[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Rust binding scripts

Test and verification scripts for the Rust bindings. They are POSIX shell
scripts and can be run from any directory. Build output goes below `rust-bind/target/`.

| Script | Purpose | CI job |
| --- | --- | --- |
| `check-configs` | Tests each parameter set and every pair, the reduced operation sets, and the backend options; runs each example in `examples/`; checks that the multilevel archive exports namespaced symbols only and does not need `randombytes`. | Cargo |
| `check-native SYMBOL-PATTERN [CPU-FLAG...]` | Builds the native backend for the host, checks that a symbol matching the pattern was linked, and runs the tests in debug and release builds. Target features come from `RUSTFLAGS`. Skips if the CPU lacks a flag. | Native backends |
| `verify-verus` | Checks the sources that the proof relies on, runs the pinned Verus over the safe crate, and compares what Verus verified and trusted, and the definitions the trusted specifications use, with the lists in `verification/`. `--update` rewrites the lists. See [`verification/README.md`](../verification/README.md). | Verus |
| `fetch-verus` | Downloads the pinned Verus release, checks its SHA-256 digest, and prints the path of the `verus` binary. `verify-verus` calls it. | Verus |
