[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# HOL Light proofs of mlkem-native

mlkem-native is a C90 implementation of ML-KEM with optional assembly
functions. This directory contains the parts of its formal verification that
use the [HOL Light](https://hol-light.github.io/) theorem prover:

- [asm_kernels](asm_kernels): Proofs for each AArch64 and x86_64 assembly
  function in mlkem-native.
- [hol_trace](hol_trace): Tool to re-check proofs by replaying their kernel
  traces, and to compare the proved statements with reviewed copies.
- [compiled_C](compiled_C): Disassembly of the library as compiled from C, as
  the starting point for proofs about the whole library.
