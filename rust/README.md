[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Rust implementation of ML-KEM

`mlkem-native-rs` is a `no_std` Rust implementation of ML-KEM, without heap
allocation. It follows the C code in [`mlkem/`](../mlkem) function by function,
and runs the same assembly on x86_64 and AArch64. [Verus](../proofs/verus)
proves that it computes the functions of FIPS 203, provided that the assembly
behaves as proved in HOL Light.

The crate is experimental: it is not published, its API may change, and its
constant-time behaviour has not been tested. The crates in
[`rust-bind/`](../rust-bind) have the same API and build the C code instead.

## Example

```rust
use mlkem_native_rs::{mlkem768, Error};

/// Runs a key exchange. The coins must come from a secure random number
/// generator.
fn key_exchange(
    keypair_coins: &[u8; mlkem768::KEYPAIR_COINS_BYTES],
    encapsulation_coins: &[u8; mlkem768::ENCAPSULATION_COINS_BYTES],
) -> Result<(), Error> {
    // The receiver generates a key pair.
    let mut public_key = mlkem768::PublicKey::uninit();
    let mut secret_key = mlkem768::SecretKey::uninit();
    mlkem768::keypair_derand(keypair_coins, &mut public_key, &mut secret_key)?;

    // The sender encapsulates to the receiver's public key.
    let mut ciphertext = mlkem768::Ciphertext::uninit();
    let mut sender_secret = mlkem768::SharedSecret::uninit();
    mlkem768::encapsulate_derand(
        &public_key,
        encapsulation_coins,
        &mut ciphertext,
        &mut sender_secret,
    )?;

    // The receiver decapsulates the ciphertext.
    let mut receiver_secret = mlkem768::SharedSecret::uninit();
    mlkem768::decapsulate(&secret_key, &ciphertext, &mut receiver_secret)?;
    assert_eq!(sender_secret.as_bytes(), receiver_secret.as_bytes());
    Ok(())
}
```

## Configuration

The options are those of the C code, under names that suit Cargo.
[`config.rs`](mlkem-native-rs/src/config.rs) documents each option.

| Cargo feature | Effect | Default |
| --- | --- | --- |
| `mlkem512`, `mlkem768`, `mlkem1024` | Parameter sets to build | On |
| `keygen`, `encapsulate`, `decapsulate` | Operations to build | On |
| `native_backend_arith`, `native_backend_fips202` | Assembly for the arithmetic and for Keccak | Off |
| `randomized` | Functions that call an external `randombytes` | Off |
| `pct` | Pairwise consistency test after key generation | Off |
| `capi` | C API of `mlkem_native.h` | Off |

As in C, the target features select the assembly at compile time, for example
`-C target-feature=+avx2,+bmi1,+bmi2`. With
`--cfg mlkem_native_runtime_cpu_detect`, the x86_64 assembly is always built,
and CPUID decides at run time. As in C, the target feature `avx2` alone selects
assembly that also needs BMI2 and POPCNT. Options that remove or weaken code,
such as `mlkem_native_no_asm`, are also `--cfg` options, so that only the final
program can set them.

Some options of the C code are missing: a custom allocator, a context
parameter, custom FIPS 202 code and `MLK_CONFIG_FIPS202_CAN_FAIL`.
[`options.yml`](../test/configs/options.yml) lists every option with its
equivalent in Rust, or the reason why there is none.

## Tests

`IMPL=rust` links the C test programs to the Rust library, with no C code from
`mlkem/`. Run from the root of the repository, in the nix shell `rust`:

```sh
make test IMPL=rust
scripts/tests all --impl rust
scripts/tests all --impl rust --config serial-fips202
scripts/tests all --impl rust --cflags=-DMLKEM_DEBUG  # with debug assertions
```

`OPT`, `AUTO`, `--platform` and `--config` have the same meaning as for C. Cross
builds with `--platform` need a Rust toolchain with that target, which the nix
shells do not have. `scripts/build` translates the resulting compiler flags to
Cargo features and target features. The programs for allocation, FIPS 202 failures and component
benchmarks rely on C internals and are left out.

Two more commands test the Rust side alone:

```sh
rust/scripts/check-config     # same options and assembly in C and Rust
cd rust && cargo test         # API tests of rust-bind/, with portable code
```

The unit tests compare each assembly function with the portable code. They need
the features for the assembly:

```sh
cd rust && RUSTFLAGS="--cfg mlkem_native_runtime_cpu_detect" \
  cargo test --features native_backend_arith,native_backend_fips202
```

Not tested yet: constant-time behaviour, big-endian targets, macOS and Windows.

## Correspondence of C and Rust code

The Rust code keeps the names, the control flow and the order of operations of
the C code, so that a change to one can be carried over to the other. A
difference needs a reason, given here or next to the code.

| Code | Difference from C | Reason |
| --- | --- | --- |
| NTT layers | `assert!` on the block bounds before the inner loop | Without it, bounds checks make portable encapsulation 11% slower |
| `gen_matrix` | A helper function returns the four matrix entries for `poly_rej_uniform_x4` | Safe Rust cannot borrow four entries mutably by index |
| Keccak: adding and extracting bytes | Works on 64-bit words, and on bytes for the rest | Safe Rust cannot access the state as bytes, as C does on little-endian systems |
| `*_getnoise_*` in `indcpa.rs` | `match` on the vector length | Replaces `#if MLKEM_K`; also splits the vectors into separate borrows |
| Cleanup and errors | `Drop` and `?`; functions ending in `_inner` hold the part before the cleanup label | Replace `goto cleanup` and `MLK_CHECK` |
| Buffer lengths | Part of the slice or array type | Replace length arguments |
| CPU detection | `mlkem_native_runtime_cpu_detect` | In C, the user supplies this check |

## Changing the code

- **Portable C code:** make the same change to the Rust code.
- **Rust code:** make the same change to the annotated copy that Verus checks.
  See
  [Changing the Rust code](../proofs/verus/README.md#changing-the-rust-code).
- **Options of the C code:** add an entry to `options.yml`.
- **Assembly:** run `scripts/autogen`, which generates the Rust declarations
  and constant tables, also in the copy for Verus. `build.rs` takes the
  instructions from the `.S` files in `mlkem/src/`.

## Directories

| Path | Content |
| --- | --- |
| `mlkem-native-rs/` | Implementation |
| `mlkem-native-capi/` | Static library with the C API, for the C tests |
| `scripts/` | Build for `IMPL=rust`, and comparison of the C and Rust configurations |
