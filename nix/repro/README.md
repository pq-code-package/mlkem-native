[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Reproducible library builds

The builds in this directory compile the portable C code of mlkem-native
into a shared library, `libmlkem.so`, that is byte-identical no matter which
machine builds it. For example, an AArch64 machine and an x86-64 machine
produce the same x86-64 library. This lets a proof about the machine code,
such as those in [nativity](https://github.com/hol-light-family/nativity),
refer to a binary that anyone can rebuild from source.

The libraries are cross-compiled. Building does not need an emulator, a
container, or a remote builder.

## Build a library

You need Nix with flakes enabled; see [CONTRIBUTING.md](../../CONTRIBUTING.md).
From the root of the repository, choose a target, a compiler, and an
optimization level:

```sh
nix build .#repro.x86_64.clang17.O3
sha256sum result/libmlkem.so
```

| Part | Values |
| --- | --- |
| Target | `x86_64` and `aarch64` (Linux), `rv32im` (ILP32) |
| Compiler | `clang17` (17.0.6) and `gcc12` (12.3.0) for `x86_64` and `aarch64`, `clang21` (21.1.8) for `rv32im` |
| Optimization level | `O1`, `O3`, `Os` |

If the host and target architectures differ, the first `gcc12` build
compiles a GCC cross compiler from source. The Clang builds run on Linux and
macOS hosts, and `gcc12` on Linux hosts. On macOS, the first build compiles
GNU binutils from source.

Each library contains ML-KEM-512, ML-KEM-768 and ML-KEM-1024 without native
backends, compiled as the single C file
[mlkem_native_all.c](../../examples/monolithic_build_multilevel/mlkem_native_all.c).
It imports `randombytes`, and depending on the compiler also `memcpy` and
`memset`. On AArch64, it also imports the stack protector symbols.

## Compare machines

`.#repro.clang` contains all Clang builds and `.#repro.all` contains all
builds. Both come with a `SHA256SUMS` file. Run this on each machine
and compare the output:

```sh
nix build .#repro.all
cat result/SHA256SUMS
```

The [Reproducible builds](../../.github/workflows/repro.yml) workflow does
this for `.#repro.clang` on x86-64 and AArch64 Linux. Start it by hand to
include macOS, or with `builds` set to `all` to compare GCC on Linux.

## Build another version of the source

To build a different checkout with the compilers and flags of this one, pass
its path as `src`:

```sh
nix-build nix/repro --arg src /path/to/mlkem-native -A x86_64.gcc12.O3
```

## Sources of variation

[default.nix](default.nix) fixes each input that can change the library:

- **Compiler and linker.** Pinned nixpkgs revisions provide them. They run
  without the nixpkgs compiler wrapper, which adds code generation flags
  that depend on the nixpkgs release and an rpath that depends on the
  directory of the shell.
- **Flags.** `default.nix` lists all compiler flags. `-g` is one of them: at
  `O3`, Clang generates different code for mlkem-native with and without it.
- **Headers.** Nix downloads the C library headers as data: glibc for
  `x86_64` and `aarch64`, and the musl headers of Zig for `rv32im`. The
  compilers search no other directories except their own.
- **Paths.** `-fdebug-prefix-map` replaces the source, compiler, and libc
  directories in the debug information. The build fails if the library still
  contains a path to a Nix package or the build directory.
