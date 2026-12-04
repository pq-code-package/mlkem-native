[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Verifying mlkem-native-rs

Verus checks every call from the safe crate into C against the CBMC contract
of the C function in `mlkem/src/kem.h`. The proof runs on the production
sources, unchanged: `ffi_adapter.rs` includes the sys crate and the safe
crate. Normal Cargo builds erase all Verus-only code and need no Verus
installation.

The safe crate keeps the proof out of its public API:

| File | Contents | Role in the proof |
| --- | --- | --- |
| `src/lib.rs` | The public API: key types, `Result` and error mapping | None. It contains no Verus code and no `unsafe`, and calls only `low_level`. |
| `src/low_level.rs` | One safe function per C function, taking references and returning the raw result code | Verified. All calls into C are here. |
| `src/ffi.rs` | One wrapper per C function around the native call | Trusted. The specifications restate the CBMC contracts. |
| `src/ptr.rs` | `mut_ptr` and `shared_ptr`, which turn references into pointers | Trusted. |
| `src/proof.rs` | Permission type, lemmas and spec predicates | Verus only; Cargo builds do not compile it. |
| `src/ghost.rs` | The ghost-code macros for Cargo builds, which expand to nothing | None. |

## Running

From `rust-bind/`:

```sh
scripts/verify-verus
```

The proof run enables all three parameter sets and all five operations.
After a reviewed change to a trusted item, the set of verified functions, or
code that only one build compiles, `scripts/verify-verus --update` rewrites
the lists in this directory.

`scripts/fetch-verus` downloads the pinned Verus release, checks its SHA-256
digest, and extracts it below `rust-bind/target/verus/`:

```text
Version: 0.2026.08.23.fbbbbcf
Commit:  fbbbbcf3085c4c14f5566690eced4ed3bd659fed
Rust:    1.97.1
```

## What Is Proved

For every call into C, Verus checks that:

- The pointer passed for each argument is the pointer of the array its
  permission describes: the same address and the same provenance.
- Each region has the size of its C parameter and is initialized.
- All regions of the call are pairwise disjoint.
- The result is one of the return values of the CBMC contract.

All calls into C are in `low_level.rs`, which Verus verifies.
`verify-verus` makes sure that no other function can make such calls
(see [Trusted Items](#trusted-items)).

Outside the scope of the proof are:

- Cryptographic correctness or security of ML-KEM.
- Correctness of the C implementation, compiler, linker, or assembly.
- Entropy or independence of caller-supplied coins.
- Constant-time generated code.
- Secrets left on the stack. Compilers may copy values freely; `zeroize` and
  the `Drop` implementations clear only the final value.
- The order of two arguments of the same size. `enc_derand`'s shared secret
  and coins are both 32 bytes, for example, and swapping them verifies.

## How It Works

**FFI wrappers.** For each parameter set, `src/ffi.rs` has one wrapper per
C function: `check_pk`, `check_sk`, `keypair_derand`, `enc_derand` and
`dec`, for the `mlk_kem_*` function of the same name in `mlkem/src/kem.h`.
Each wrapper has the C signature, and its body is the single call into
`mlkem-native-sys`. Its specification restates the `__contract__` of the C
function, with permissions as ghost arguments. The contract lives on a
wrapper because Verus attaches ghost arguments only to functions with a
body. The clauses map as follows:

| CBMC | Verus |
| --- | --- |
| `memory_no_alias(p, n)` | a permission for `n` bytes at the address of `p`, initialized, plus pairwise `ranges_disjoint` with every other argument |
| `assigns(memory_slice(p, n))` | the permission for `p` is a `BytesMut`; all other permissions are shared `PointsTo`s and so unchanged |
| `ensures(return_value == ...)` | the same return set |
| `array_unchanged_or_zeroized_u8` on error | `unchanged_or_zeroized` on error |

The return sets match the contracts exactly, so key generation keeps the RNG
and PCT failure codes although the managed build disables both.

**Safe bindings.** For each parameter set, `src/low_level.rs` has one safe
function per wrapper, with the same name and arguments in the same order,
taking `&mut [u8; N]` for outputs and `&[u8; N]` for inputs. It returns the
raw result code; `src/lib.rs` turns that into a `Result`. Verus proves that
each function meets the contract of the wrapper it calls, for every choice
of references.

**Sizes.** The wrapper specifications use the sizes in `mlkem-native-sys`.
autogen generates that crate's `src/lib.rs` from `mlkem/mlkem_native.h`: the
sizes come from the array sizes of the C parameters, the error codes from
the `MLK_ERR_*` macros, and each declaration from the C prototype, with its
parameters in the same order. `lint` fails if the file differs from what
autogen generates.

**Pointers and permissions.** The safe bindings get every pointer from
`mut_ptr(&mut [u8; N])` or `shared_ptr(&[u8; N])` in `src/ptr.rs`. Under
Verus, the same call also returns a permission for the memory of that
pointer: a `BytesMut` (`src/proof.rs`) for an output, and `vstd`'s shared
`&PointsTo` for an input. The permission records the pointer's address and
provenance. A pointer with the right address but another provenance, for
example one rebuilt from an integer, does not match the permission. A
permission carries the lifetime of the borrow it came from, so it cannot
outlive its array. The fields of a `BytesMut` are private, so it cannot be
moved to another array. The helpers follow `cast_mut_ref_to_ptr` and
`shr_ref_points_to` in `vstd::raw_ptr` on the Verus `verify-rustlib` branch,
which is newer than the pinned release.

**Disjointness.** CBMC DFCC treats `__CPROVER_is_fresh(ptr, len)` as a valid
byte region disjoint from every other fresh region of the same contract
(`diffblue/cbmc#8603`, commit `d4a1c6d33ab41b3ef416bb5fd812d2050ecc9fd7`).
`ranges_disjoint` expresses the same half-open range condition. The safe
bindings prove it with `BytesMut::disjoint_mut` and
`BytesMut::disjoint_ref`, which Verus verifies from `vstd`'s
`PointsTo::is_disjoint`. That needs one of the two permissions to be
exclusive, so for two borrowed inputs the binding takes a copy: `enc_derand`
copies the coins and `dec` copies the ciphertext into local arrays first.

**Outputs.** C writes into zero-initialized `PublicKey`, `SecretKey`,
`Ciphertext` and `SharedSecret` values. Writing bytes into initialized memory
leaves it initialized, so every output stays initialized and the proof uses
only facts from the contracts.

**Ghost code.** The ghost arguments are attributes (`verus_spec(with ...)`,
`proof_with!`, `proof!`, `proof_decl!`). Normal builds erase them, using the
empty macros in `src/ghost.rs`: the wrappers keep the C signatures, and the
pointers passed to C come from the same code in both builds.

## Trusted Items

Verus trusts these `external_body` items, listed with digests of their
specifications in `trusted-declarations.txt`:

| Item | Why it is trusted |
| --- | --- |
| The five FFI wrappers of each parameter set | Their specifications restate the CBMC contracts. |
| `mut_ptr`, `shared_ptr` | They stand in for `vstd` functions newer than the pinned Verus release. |
| `size_of_byte_array` | It states that `[u8; N]` occupies `N` bytes for `N <= isize::MAX`, a layout fact that `PointsTo::is_disjoint` needs. |
| `zeroize` in `ffi_adapter.rs` | A stand-in for the `zeroize` crate in the verification driver. Its specification is empty. |

The trusted specifications use spec functions and constants: the
`ranges_disjoint`, `unchanged_or_zeroized`, `zeroized` and `ptr_is_ref`
predicates and the `BytesMut` accessors in `src/proof.rs`, and the sizes
and error codes of `mlkem-native-sys`. Changing one of their definitions
changes what the trusted specifications mean, so `trusted-declarations.txt`
lists them too, with digests of their definitions. The file groups the
items by source file, and the comment above each group says what to check
when one of its items changes.

After the proof, `scripts/verify-verus` reads the VIR log that Verus
writes, which is Verus's representation of the crate after macro expansion.
It rejects a trusted item or definition that is missing from the list or
whose digest changed, any `assume_specification`, `assume` or `admit`, and
any change to the set of verified functions in `verified-functions.txt`.

Before the proof, it checks what Verus does not see:

- Each FFI wrapper's body is exactly the native call of the same name, with
  the wrapper's parameters in order, and nothing in the safe crate can
  shadow `mlkem_native_sys`.
- `mut_ptr` and `shared_ptr` return the pointer of their borrow.
- The safe crate denies `unsafe_code`, and every `allow(unsafe_code)` is on a
  function that Verus verifies or trusts. An unverified function therefore
  cannot call the FFI wrappers or C.
- `src/lib.rs` contains no Verus code and no `unsafe`.
- Code that only one build compiles is on the reviewed list in
  `ghost-cfgs.txt`, and the Cargo versions of the ghost-code macros expand
  to nothing.
- The C contracts and the CBMC configuration are unchanged
  (`trusted-source-digests.txt`).

Beyond these items, the proof relies on the pinned Verus toolchain, `vstd`,
the Rust compiler and the solver; on autogen's translation of
`mlkem_native.h` into the sys declarations; on the C contracts and their CBMC
proofs; and on the C implementation, compiler, assembler and linker.
