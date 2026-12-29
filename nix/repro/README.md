[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Reproducible builds of the mlkem-native library

mlkem-native is a C90 implementation of ML-KEM. The Nix builds in this
directory compile its portable C code into a shared library, `libmlkem.so`,
that is byte-identical on every build machine. For example, an AArch64 machine
and an x86-64 machine produce the same x86-64 library. A proof about the
machine code, such as those in
[nativity](https://github.com/hol-light-family/nativity), can therefore refer
to a binary that anyone can rebuild from source.

Nix cross-compiles the libraries on the build machine itself, for every
target.

## Building a library

Prerequisite: Nix with flakes enabled, see
[CONTRIBUTING.md](../../CONTRIBUTING.md). From the root of the repository,
choose a target, a compiler, and an optimization level:

```sh
nix build .#repro.x86_64.clang17.O3
sha256sum result/libmlkem.so
```

| Part | Values |
| --- | --- |
| Target | `x86_64` and `aarch64` (Linux), `rv32im` (ILP32) |
| Compiler | `clang17` (17.0.6) and `gcc12` (12.3.0) for `x86_64` and `aarch64`, `clang21` (21.1.8) for `rv32im` |
| Optimization level | `O1`, `O3`, `Os` |

The Clang builds run on Linux and macOS hosts, and the `gcc12` builds on Linux
hosts. Two builds take longer the first time, because Nix compiles a tool from
source:

- `gcc12` for a target other than the host architecture needs a GCC cross
  compiler.
- Every build on macOS needs GNU binutils.

Each library contains ML-KEM-512, ML-KEM-768 and ML-KEM-1024 without native
backends, compiled as the single C file
[mlkem_native_all.c](../../examples/monolithic_build_multilevel/mlkem_native_all.c).
It imports `randombytes`, and depending on the compiler also `memcpy` and
`memset`. On AArch64, it also imports the stack protector symbols.

[libmlkem.map](libmlkem.map) lists the exported functions. A new function in
the mlkem-native API has to be added there by hand.

## Disassembly of a library

Next to each `libmlkem.so`, the build writes `libmlkem.S`, one assembly file
for the whole library. It assembles to the bytes of the library as loaded at
address 0, from the first section up to the end of the code and `.rodata`. The
build reassembles the file and fails if a byte differs.

The code is given as instructions, with labels from the symbol table of the
library, and everything else as data. The label `memcpy_plt` marks the stub
that calls the imported function `memcpy`.

An instruction is given as bytes, with the disassembly in a comment, in two
cases:

- It refers to an address outside of the file, such as the global offset
  table. On AArch64, this includes every `adrp`.
- The assembler would choose another encoding, as for many `nop`
  instructions on x86-64.

On `rv32im`, two instructions together form an address: `auipc` and, for a
call, `jalr`. Both keep their numbers, and a comment at the second one names
the address:

```text
        auipc ra, 0x9
        jalr 0x410(ra)  // mlkem_keccakf1600_permute
```

### Sections outside of the file

- The ELF header and the program headers come before the first section. The
  ELF header changes with the size of the debug information, and so with each
  line added to the C code.
- The dynamic section and the global offset table follow the code and
  `.rodata`. On `x86_64` and `aarch64`, so does `.eh_frame`, the data for
  unwinding the stack.

### Checking a file by hand

On `x86_64` and `aarch64`, the bytes have the same position in `libmlkem.so`
as in memory. On a machine of the same architecture, assemble the file and
compare it with that part of the library. `START` is the first address in the
comment at the top of `libmlkem.S`, such as `0x238`:

```sh
gcc -c result/libmlkem.S -o image.o
objcopy -O binary -j .text image.o image.bin
cmp -n "$(wc -c < image.bin)" -i 0:START image.bin result/libmlkem.so
```

`cmp` prints nothing if the bytes are equal.

## Updating the checked-in disassembly

The `libmlkem.S` of every build is checked in, as described in
[compiled_C](../../proofs/hol_light/compiled_C/README.md). A change to the C
code that changes the generated code has to update these files:

1. In the nix shell, generate the C code and then these files:

   ```sh
   autogen
   autogen --update-prebuilt
   ```

2. If the second command reports skipped builds, they need a GCC cross
   compiler built from source. On Linux, let Nix build it:

   ```sh
   autogen --update-prebuilt --force-cross
   ```

   On macOS, take the skipped files from the `prebuilt-x86_64` and
   `prebuilt-aarch64` artifacts of the failed
   [Reproducible builds](../../.github/workflows/repro.yml) workflow.

CI runs `autogen --update-prebuilt --dry-run`, which fails if a file is out
of date. It checks the `gcc12` builds for `x86_64` on an x86-64 machine and
those for `aarch64` on an AArch64 machine.

## Comparing machines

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

## Building another version of the source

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
