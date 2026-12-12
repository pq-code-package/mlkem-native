[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Rust binding scripts

`tests` runs the tests of the Rust bindings, in the style of
`scripts/tests` of the mlkem-native repository, which runs the C tests.

| Command | Runs |
| --- | --- |
| `func` | `cargo test` for both crates: the unit, integration and documentation tests |
| `kat` | The binaries of [`test/kat/`](../test/kat), checked against `kat-sha256` in `META.yml` |
| `examples` | Each program in [`examples/`](../examples), with the features it selects |
| `acvp` | The binaries of [`test/acvp/`](../test/acvp) on the NIST ACVP test vectors |
| `wycheproof` | The binaries of [`test/wycheproof/`](../test/wycheproof) on the Wycheproof test vectors |
| `all` | `func`, `kat`, `examples`, `acvp` and `wycheproof` |

Each command tests one configuration:

- `--features` takes a comma-separated list of Cargo features of
  `mlkem-native`, or `default` (the default) for its default features. An
  empty list fails the build, as mlkem-native needs at least one parameter
  set and one operation.
- `--cfg` takes a comma-separated list of `--cfg` options, such as
  `mlkem_native_no_asm`. It appends them to `CARGO_ENCODED_RUSTFLAGS` if
  set, or to `RUSTFLAGS` otherwise. The default is none.
  A build with `--cfg` options goes to its own directory below
  `target/`, so switching between them does not rebuild the others.

For example:

```sh
scripts/tests func --features mlkem768,decapsulate --cfg mlkem_native_no_asm
```

The examples select their own features, so `--features` does not apply to
them. `examples -l <name>` runs only the named example, for example
`-l kem_trait`; give `-l` more than once to run several. To test several
configurations, run `tests` once for each; CI does this with a matrix in
`.github/workflows/rust-bind.yml` of the mlkem-native repository.

`acvp` and `wycheproof` run the test clients of the C tests,
`test/acvp/acvp_client.py` and `test/wycheproof/wycheproof_client.py` of
the mlkem-native repository, through symlinks in `rust-bind/test/acvp/` and
`rust-bind/test/wycheproof/`. The clients download the test
vectors, start one binary per test case, and compare its output with the
expected results; `--binary` points them to the Rust binaries, which speak
the same command-line protocol as the C ones. The clients ask the binaries
which operations they support, and skip the others. They need a binary for
every parameter set, so `acvp` and `wycheproof` skip the test with a
warning if `--features` leaves one out.

For cross-built vector tests, set `EXEC_WRAPPER` to the emulator and its
arguments separated by spaces, for example `qemu-aarch64 -L /opt/sysroot`.
`kat`, `acvp` and `wycheproof` use it for every target binary, including
the `--info` probes. Relative wrapper paths resolve from `rust-bind/`.
`func` and `examples` use Cargo's target runner.

`kat` runs the binaries of the selected parameter sets, which print the
same bytes as `test/src/gen_KAT.c` of the mlkem-native repository, and
pipes the output of each into `META.py` there. `META.py` compares its
SHA-256 with `kat-sha256` in `META.yml`; both are symlinked in
`rust-bind/`. Without all three operations,
the binaries print `SKIPPED`, as `gen_KAT.c` does, and `META.py` reports a
skip. With all three, a skip fails the test.
