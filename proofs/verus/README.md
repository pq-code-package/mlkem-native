[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Verus proofs of the Rust implementation of ML-KEM

These proofs relate the Rust code in [`rust/`](../../rust) to FIPS 203. They
use [Verus](https://github.com/verus-lang/verus), which checks Rust code
against specifications with an SMT solver. They show functional correctness:
for each parameter set, key generation, encapsulation, decapsulation and the
key checks compute the functions of FIPS 203. This covers the portable code
and the code around the assembly. For the assembly, Verus assumes the theorems
proved in HOL Light.

## Running the proofs

The nix shell `verus` contains Verus and is available on x86_64 Linux. Run
from the root of the repository:

```sh
nix develop .#verus --command proofs/verus/verify --backend none
```

The run should take about a minute and end with a line like this, in which
the number of errors must be 0:

```text
verification results:: 961 verified, 0 errors
```

`--backend` selects the code to verify. No backend includes the others, so a
complete check needs several runs. CI runs all of them, and
also covers the options for CPU detection and SHA3.

| Backend | Code |
| --- | --- |
| `none` | Portable code |
| `x86_64` | AVX2 assembly |
| `x86_64-avx512` | Also Keccak for AVX-512 |
| `aarch64` | Neon assembly |
| `aarch64-sha3` | Also Keccak with the SHA3 instructions |

`--features pct` adds the pairwise consistency test after key generation, and
`--cfg` sets an option such as `mlkem_native_serial_fips202`. Arguments after
`--` go to Verus; `-- --verify-module poly` checks one module.

## Files

| Path | Content |
| --- | --- |
| [`toplevel.rs`](toplevel.rs) | Correctness theorems |
| [`specs/`](specs) | [FIPS 202](specs/fips202/README.md) and [FIPS 203](specs/fips203/README.md) in Verus |
| [`assumptions/`](assumptions) | Statements that Verus takes on trust |
| `core/src/` | Copy of the Rust code, with annotations |
| `core/lemmas/` | Lemmas for the proofs |
| `verify` | Script that runs the proofs |
| `check-hol-light` | Detection of changes to the HOL Light theorems behind `assumptions/` |
| `verus-strip`, `verus-strip-test` | Comparison of the copy with `rust/`, and its tests |

A review of the claims needs only the first three entries. Verus checks the
lemmas and annotations, and `verus-strip` checks the copy.

## Scope

`toplevel.rs` states one theorem per operation and parameter set, and theorems
for the NTT and its inverse. The proofs cover these parts:

| Part | Proved |
| --- | --- |
| `kem.rs`, operations in `api.rs` | ML-KEM, including key checks and implicit rejection |
| `indcpa.rs` | K-PKE |
| `poly.rs`, `poly_k.rs`, `compress.rs` | NTT, base multiplication, compression, serialization |
| `sampling.rs` | Rejection sampling and binomial sampling |
| `fips202/`, `symmetric.rs` | SHA3 and SHAKE, for one and four inputs |
| `verify.rs` | Results of the constant-time comparison and moves |

For all of this code, Verus also shows that array accesses stay in bounds,
arithmetic doesn't overflow, assertions hold and loops end.

The theorems for key generation, encapsulation and decapsulation have one
precondition: rejection sampling ends for the seed of the matrix. Encapsulation
and decapsulation need it only if the key passes its check. FIPS 203 sets no
limit on the bytes that sampling reads, and it is not proved that every seed
yields enough coefficients. See `sampling_terminates` in
[`pke.rs`](specs/fips203/pke.rs). Randomized key generation draws its seed
itself, so its theorem requires this for all seeds.

Key generation fails only if `randombytes` fails or, with `pct`, if the
consistency test does.

The proofs do not cover:

- the C interface in `capi.rs`, and the conversions between keys and bytes in
  `api.rs`;
- clearing of memory when a value is dropped;
- the faults that the pairwise consistency test finds. Proved is only the result
  of key generation when the test passes or fails;
- timing, and the distribution of random bytes;
- the relation to the C implementation.

The inverse NTT of the code multiplies its result by 2^16, which cancels a
factor from the base multiplication.

## Assumptions

- **Assembly.** Each native function returns the result that its HOL Light
  theorem states. [`hol_light.rs`](assumptions/hol_light.rs) repeats the
  definitions of [`mlkem_specs.ml`](../hol_light/common/mlkem_specs.ml), and
  [`hol_light_keccak.rs`](assumptions/hol_light_keccak.rs) those of
  [`keccak_spec.ml`](../hol_light/common/keccak_spec.ml), with the same names
  and formulas. The files for each architecture name the theorem behind each
  assumption. The transcription is by hand.
  `check-hol-light`, which `lint` runs, fails if a theorem or definition has
  changed since the last review. After a review, `--update` records the new
  state.
- **Assembly wrappers.** The Rust functions that call the assembly pass the
  right arguments and meet the alignment and separation that the theorems
  require.
- **Compiler barriers and CPU detection.** Value barriers return their
  argument, and the CPU detection gives the same answer on every call.
- **Zeroization and the standard library.** `zeroize` of a byte array sets it
  to zero, and three functions of the Rust standard library return the result
  in their documentation. These and the two items above are in
  [`runtime.rs`](assumptions/runtime.rs).
- **Tools.** Verus, its SMT solver Z3, and the Rust compiler are correct.

`verus-strip check` rejects `assume`, `admit`, `external_body` and similar
keywords outside `assumptions/`. It also rejects annotations that define or
import anything but ghost code, since such a definition could hide one that the
compiler uses. Verus skips functions without annotations; `verify` rejects
them unless its list `UNVERIFIED` or `assumptions/` names them.

The AVX2 backend stores the NTT of a polynomial in another order than FIPS
203. `ntt_slot` in [`toplevel.rs`](toplevel.rs) gives the
position of each coefficient, and the theorems hold for either order.

## Changing the Rust code

`rust/` contains no annotations. `scripts/autogen` updates the generated files
in both trees; all others need the steps below. `verify` first compares it with
`core/src`: without annotations, whitespace and ordinary comments, both must
have the same tokens. Doc comments have to agree.

1. Commit the change to `rust/`.
2. Merge it into the annotated copy, where `REV` is a commit at which
   both agreed:

   ```sh
   proofs/verus/verus-strip sync --base REV
   ```

   Conflicts are marked in the files, as with `git merge`.
3. Repair the proofs and run `verify` for each backend.

`verus-strip` recognises the attribute style of Verus, such as
`#[verus_spec(..)]` and `proof! { .. }`. It treats anything else as code, and
hence as a difference. `proofs/verus/verus-strip strip FILE` prints an
annotated file without its annotations.
