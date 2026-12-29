[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Machine code of the mlkem-native C library

mlkem-native is a C90 implementation of ML-KEM. This directory contains the
machine code that compilers generate from its portable C code.

The near-term goal is to host HOL Light proofs about whole prebuilt versions
of the library here, in the way of the
[nativity](https://github.com/hol-light-family/nativity) repository. They
will complement the proofs in [asm_kernels](../asm_kernels), each of which is
about a single assembly function. At present, the directory contains only the
machine code, as the starting point for these proofs.

## Prebuilt libraries

[prebuilt](prebuilt) contains the disassembly of the library for a fixed set
of targets, compilers, and optimization levels:

```text
prebuilt/{TARGET}/{COMPILER}/{LEVEL}/libmlkem.S
```

Each file is the disassembly of a shared library, `libmlkem.so`, with
ML-KEM-512, ML-KEM-768 and ML-KEM-1024. It assembles to the exact bytes of
the library's code and `.rodata`, and of the sections before them. The
library contains only portable C code.

`autogen --update-prebuilt` generates the files, and CI checks that they are
up to date. See [nix/repro](../../../nix/repro/README.md) for the file format,
the targets and compilers, and instructions for building the matching
`libmlkem.so` and for updating the files after a change to the C code.
