[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# Replacing FIPS-202

If your library has a FIPS-202[^FIPS202] implementation, you can use it instead of the one shipped with mlkem-native.

1. Replace `mlkem/src/fips202/*` by your own FIPS-202 implementation.
2. Provide replacements for the headers [`mlkem/src/fips202/fips202.h`](mlkem/src/fips202/fips202.h) and [`mlkem/src/fips202/fips202x4.h`](mlkem/src/fips202/fips202x4.h) and the
functionalities specified therein:
  * Structure definitions for `mlk_shake128ctx` and `mlk_shake128x4ctx`
  * `mlk_shake128_init()`: Initialize a SHAKE-128 context
  * `mlk_shake128_absorb_once()`: Perform a single absorb step on a SHAKE-128 context
  * `mlk_shake128_squeezeblocks()`: Squeeze SHAKE-128 context
  * `mlk_shake128_release()`: Release a SHAKE-128 context after use
  * `mlk_shake256()`, `mlk_sha3_256()`, `mlk_sha3_512()`: One-shot SHAKE-256 / SHA3-256 / SHA3-512 operations
  * `mlk_shake256x4()`: One-shot 4x-batched SHAKE-256 operation
  * `mlk_shake128x4_init()`: Initialize a 4x-batched SHAKE-128 context
  * `mlk_shake128x4_absorb_once()`: Perform a single absorb step on a 4x-batched SHAKE-128 context
  * `mlk_shake128x4_squeezeblocks()`: Squeeze 4x-batched SHAKE-128 context
  * `mlk_shake128x4_release()`: Release a 4x-batched SHAKE-128 context after use

See [`mlkem/src/fips202/fips202.h`](mlkem/src/fips202/fips202.h) and [`mlkem/src/fips202/fips202x4.h`](mlkem/src/fips202/fips202x4.h) for more details. Note that the structure
definitions may differ from those shipped with mlkem-native: In particular, you may fall back to an incremental hashing
implementation which tracks the current offset in its state.

## Implementations that can fail

By default, the functions of a custom FIPS-202 implementation return `void` and cannot fail. If your implementation can
fail, set `MLK_CONFIG_FIPS202_CAN_FAIL`. All functions listed above,
including `*_init()` and `*_release()`, must then return an `int`: 0 on success, and any non-zero value on failure.
If any call fails, the public API function returns `MLK_ERR_FIPS202_FAIL`, and its
output buffers are left unmodified or zeroized. Whether a call fails must not depend on the contents
of its input and output buffers or of the FIPS-202 state, as these can be secret. It may depend on the lengths of
the inputs and outputs, which are public.

If `MLK_CONFIG_FIPS202_CAN_FAIL` is not set, return values of a custom implementation are ignored. To catch an
implementation that returns error codes without setting `MLK_CONFIG_FIPS202_CAN_FAIL`, mlkem-native makes the compiler
report any non-`void` return; GCC and clang report this only with `-Wpedantic`.

mlkem-native calls `*_release()` exactly once after every `*_init()`, even if `*_init()` or a later call on the
context failed; after a failure, `*_release()` is the only call made on that context. `*_release()` must be safe to
call in whatever state the last call left the context, and must free all its resources.

The FIPS-202 implementation shipped with mlkem-native never fails. In the next major version (v3), custom
implementations are planned to always return `int`, and `MLK_CONFIG_FIPS202_CAN_FAIL` will be removed.

## Low-level Keccak API (optional)

The FIPS-202 implementation shipped with mlkem-native also gives direct access to Keccak-f1600 and its 4x-batched
version. A custom FIPS-202 implementation can do the same, and announce it through the following flags:

  * `MLK_FIPS202_HAS_KECCAK`, defined by the replacement for `fips202.h`: The header also provides `MLK_KECCAK_LANES`,
    `mlk_keccakf1600_permute()`, `mlk_keccakf1600_xor_bytes()` and `mlk_keccakf1600_extract_bytes()`.
  * `MLK_FIPS202X4_HAS_KECCAK`, defined by the replacement for `fips202x4.h`: The header also provides `MLK_KECCAK_WAY`,
    `mlk_keccakf1600x4_permute()`, `mlk_keccakf1600x4_xor_bytes()` and `mlk_keccakf1600x4_extract_bytes()`.

These constants and functions must have exactly the API of
[`mlkem/src/fips202/keccakf1600.h`](mlkem/src/fips202/keccakf1600.h), including the layout of the state described there.
In particular, the functions return `void` and must not fail, even if `MLK_CONFIG_FIPS202_CAN_FAIL` is set.

If both flags are defined, mlkem-native hashes the public key while it samples the matrix, which also needs
`SHA3_256_RATE` from `fips202.h`. This speeds up ML-KEM-768 and ML-KEM-1024 if the 4x-batched permutation takes less
time than four single ones, and ML-KEM-512 if it takes less time than two. Do not define `MLK_FIPS202X4_HAS_KECCAK` if
your implementation does not batch: encapsulation and decapsulation could then become slower.

## Example

See [`examples/bring_your_own_fips202/`](examples/bring_your_own_fips202/) for an example how to use a custom FIPS-202
implementation.

<!--- bibliography --->
[^FIPS202]: National Institute of Standards and Technology: FIPS202 SHA-3 Standard: Permutation-Based Hash and Extendable-Output Functions, [https://csrc.nist.gov/pubs/fips/202/final](https://csrc.nist.gov/pubs/fips/202/final)
