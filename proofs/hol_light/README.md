[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# HOL Light proofs

This directory contains proofs for all AArch64, x86_64 and RV32IM assembly in mlkem-native.
They are written in the [HOL Light](https://hol-light.github.io/) theorem prover, utilizing the assembly verification
infrastructure from [s2n-bignum](https://github.com/awslabs/s2n-bignum).

The proofs cover three properties:
- **Functional correctness:** The assembly computes the right answer.
- **Memory safety:** The assembly only accesses memory within the bounds of what is provided or allocated.
- **Secret-independent timing (constant-time):** The assembly is free of secret-dependent control flow, memory access patterns, and variable-latency instructions.

The one exception is rejection sampling (`rej_uniform_aarch64_asm` and `rej_uniform_avx2_asm`), which is proved
functionally correct and memory-safe, but not constant-time. Rejection sampling operates on public data only and is
safely variable-time, so no constant-time proof is needed.

For RV32IM, the timing claim follows the s2n-bignum RISC-V model. In
particular, `MUL` and `MULH` are modeled without operand-dependent timing
events. The proof therefore applies to implementations where those
instructions have fixed latency, or where any operand-dependent latency is
otherwise excluded from the attacker model.

See [SOUNDNESS.md](../../SOUNDNESS.md) for a detailed analysis of the scope, assumptions and risks of the formal verification efforts.
Since proof scripts are OCaml code that could bypass HOL Light's kernel, the proofs can also be re-checked by replaying
their kernel traces in a separate kernel and comparing definitions and statements with *accepted* copies: reviewed
text files, checked into [hol_trace/accepted/](hol_trace/accepted), that record which definitions each proof may rely on
and which theorems it claims. See [hol_trace/README.md](hol_trace/README.md).

Each function is proved in a separate `.ml` file in [aarch64/proofs/](aarch64/proofs), [x86_64/proofs/](x86_64/proofs) and [riscv32/proofs/](riscv32/proofs). Each file
contains the byte code being verified, as well as the specification that is being proved.

## Primer

Proofs are 'post-hoc' in the sense that HOL-Light/s2n-bignum operate on the final object code. In particular, the means by which the code was generated (including the SLOTHY[^SLOTHY] superoptimizer) need not be trusted.

Specifications are essentially [Hoare triples](https://en.wikipedia.org/wiki/Hoare_logic), with the noteworthy difference that the program is implicit as the content of memory at the PC; which is asserted to
be the code under verification as part of the precondition. For example, the following is the specification of the aarch64 `poly_reduce` function:

```ocaml
 (* For all (abbreviated by `!` in HOL):
    - a: Source pointer
    - pc: Current value of Program Counter (PC)
    - returnaddress: Return address in the link register *)
`!a x pc returnaddress.
    (* Assume that the program and the source pointer don't overlap *)
    nonoverlapping (word pc,0x124) (a,512)
    ==> ensures arm
      (* Precondition *)
      (\s. (* The memory at the current PC is the byte-code of poly_reduce() *)
        aligned_bytes_loaded s (word pc) mlkem_poly_reduce_mc /\
        read PC s = word pc /\
        (* The return address is stored in the link register (LR) *)
        read X30 s = returnaddress /\
        (* The source pointer is in X0 *)
        C_ARGUMENTS [a] s /\
        (* Give a name to the memory contents at the source pointer *)
        !i. i < 256
            ==> read(memory :> bytes16(word_add a (word(2 * i)))) s = x i)
      (* Postcondition: Eventually we reach a state where ... *)
      (\s.
        (* The PC is the original value of the link register *)
        read PC s = returnaddress /\
        (* The integers represented by the final memory contents
         * are the unsigned canonical reductions mod 3329
         * of the integers represented by the original memory contents. *)
        !i. i < 256
            ==> ival(read(memory :> bytes16 (word_add a (word(2 * i)))) s) =
                ival(x i) rem &3329)
      (* Footprint: The program may modify (only) the ABI permitted registers
       * and flags, and the memory contents at the source pointer. *)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(a,512)])`
```

## Secret-independent timing

The s2n-bignum formal model introduces the notion of *microarchitectural events* — flagging instructions that are
known to exhibit variable timing or influence timing otherwise (e.g., through caches). Examples are branches,
load/store instructions, or variable-time instructions such as divisions. The constant-time specifications then
posit that the trace of microarchitectural events emitted by a program can be expressed as a function of public
variables such as input/output pointers or pointers to constant tables. Conversely, and somewhat implicitly, the
absence of the (possibly secret) _data_ behind those pointers as a parameter to the event-generating function
implies that there are no secret-dependent branches, load/stores, etc.

This formal notion does not and cannot guarantee that the hardware executes instructions in constant time:
unmodeled microarchitectural effects such as speculative execution or Hertzbleed-style frequency scaling can still
leak information. See [SOUNDNESS.md](../../SOUNDNESS.md) for a full discussion of the scope, assumptions, and
limitations.

## Reproducing the proofs

To reproduce the proofs, enter the nix shell via

```bash
nix develop --experimental-features 'nix-command flakes'
```

from mlkem-native's base directory. Then

```bash
make -C proofs/hol_light/aarch64
```
or

```bash
make -C proofs/hol_light/x86_64
```

will build and run the proofs. Note that this make take hours even on powerful machines.

For RV32IM, use the shell containing the cross toolchain:

```bash
nix develop .#hol_light-cross-riscv32 --experimental-features 'nix-command flakes'
make -C proofs/hol_light/riscv32
```

For convenience, you can also use `tests hol_light` which wraps the `make` invocation above. Pass `-a riscv32` for the
RV32IM proofs; see `tests hol_light --help`.

Each proof's definitions and main theorems are also recorded in accepted files under
[hol_trace/accepted/](hol_trace/accepted), which CI checks by replaying the proof in a separate HOL Light process
that loads none of s2n-bignum or the proof scripts. **When you change or add a proof, update its accepted files**
with `scripts/autogen --hol-trace-defs FUNC` in the `hol_light` nix shell, review the diff and commit it with the proof;
see [Changing or adding a proof](hol_trace/README.md#changing-or-adding-a-proof).

The proofs are about the machine code in these object files. To check that a build of
mlkem-native contains the same code, build it with `make CHECK_BINARY=1`, or run
`check-binary FILE ...` on any ELF object, library or executable; see
[hol_trace/README.md](hol_trace/README.md#how-it-works) and [BUILDING.md](../../BUILDING.md).

## Interactive proof development

For interactive proof development, start the HOL Light server:

```bash
hol-server [port]  # default port is 2012
```

Then use the [HOL Light extension for VS Code](https://marketplace.visualstudio.com/items?itemName=monadius.hol-light-simple)
to connect and send commands interactively.

Alternatively, send commands using netcat:

```bash
echo '1+1;;' | nc -w 5 127.0.0.1 2012
```

## What is covered?

All AArch64, x86_64 and RV32IM assembly routines used in mlkem-native are covered.

### AArch64

- ML-KEM Arithmetic:
  * AArch64 forward NTT: [mlkem_ntt_aarch64_asm.S](aarch64/mlkem/mlkem_ntt_aarch64_asm.S)
  * AArch64 inverse NTT: [mlkem_intt_aarch64_asm.S](aarch64/mlkem/mlkem_intt_aarch64_asm.S)
  * AArch64 base multiplications: [mlkem_polyvec_basemul_acc_montgomery_cached_k2_aarch64_asm.S](aarch64/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k2_aarch64_asm.S) [mlkem_polyvec_basemul_acc_montgomery_cached_k3_aarch64_asm.S](aarch64/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k3_aarch64_asm.S) [mlkem_polyvec_basemul_acc_montgomery_cached_k4_aarch64_asm.S](aarch64/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k4_aarch64_asm.S)
  * AArch64 conversion to Montgomery form: [mlkem_poly_tomont_aarch64_asm.S](aarch64/mlkem/mlkem_poly_tomont_aarch64_asm.S)
  * AArch64 modular reduction: [mlkem_poly_reduce_aarch64_asm.S](aarch64/mlkem/mlkem_poly_reduce_aarch64_asm.S)
  * AArch64 'multiplication cache' computation: [mlkem_poly_mulcache_compute_aarch64_asm.S](aarch64/mlkem/mlkem_poly_mulcache_compute_aarch64_asm.S)
  * AArch64 rejection sampling: [mlkem_rej_uniform_aarch64_asm.S](aarch64/mlkem/mlkem_rej_uniform_aarch64_asm.S)
  * AArch64 polynomial compression: [mlkem_poly_tobytes_aarch64_asm.S](aarch64/mlkem/mlkem_poly_tobytes_aarch64_asm.S) [mlkem_poly_compress_d4_aarch64_asm.S](aarch64/mlkem/mlkem_poly_compress_d4_aarch64_asm.S) [mlkem_poly_compress_d5_aarch64_asm.S](aarch64/mlkem/mlkem_poly_compress_d5_aarch64_asm.S) [mlkem_poly_compress_d10_aarch64_asm.S](aarch64/mlkem/mlkem_poly_compress_d10_aarch64_asm.S) [mlkem_poly_compress_d11_aarch64_asm.S](aarch64/mlkem/mlkem_poly_compress_d11_aarch64_asm.S)
  * AArch64 polynomial decompression: [mlkem_poly_decompress_d4_aarch64_asm.S](aarch64/mlkem/mlkem_poly_decompress_d4_aarch64_asm.S) [mlkem_poly_decompress_d5_aarch64_asm.S](aarch64/mlkem/mlkem_poly_decompress_d5_aarch64_asm.S) [mlkem_poly_decompress_d10_aarch64_asm.S](aarch64/mlkem/mlkem_poly_decompress_d10_aarch64_asm.S) [mlkem_poly_decompress_d11_aarch64_asm.S](aarch64/mlkem/mlkem_poly_decompress_d11_aarch64_asm.S)
  * AArch64 polynomial deserialization: [mlkem_poly_frombytes_aarch64_asm.S](aarch64/mlkem/mlkem_poly_frombytes_aarch64_asm.S)
- FIPS202:
  * Keccak-F1600 using lazy rotations[^HYBRID]: [keccak_f1600_x1_scalar_aarch64_asm.S](aarch64/mlkem/keccak_f1600_x1_scalar_aarch64_asm.S)
  * Keccak-F1600 using v8.4-A SHA3 instructions: [keccak_f1600_x1_v84a_aarch64_asm.S](aarch64/mlkem/keccak_f1600_x1_v84a_aarch64_asm.S)
  * 2-fold Keccak-F1600 using v8.4-A SHA3 instructions: [keccak_f1600_x2_v84a_aarch64_asm.S](aarch64/mlkem/keccak_f1600_x2_v84a_aarch64_asm.S)
  * 'Hybrid' 4-fold Keccak-F1600 using scalar and v8-A Neon instructions: [keccak_f1600_x4_v8a_scalar_hybrid_aarch64_asm.S](aarch64/mlkem/keccak_f1600_x4_v8a_scalar_hybrid_aarch64_asm.S)
  * 'Triple hybrid' 4-fold Keccak-F1600 using scalar, v8-A Neon and v8.4-A+SHA3 Neon instructions:[keccak_f1600_x4_v8a_v84a_scalar_hybrid_aarch64_asm.S](aarch64/mlkem/keccak_f1600_x4_v8a_v84a_scalar_hybrid_aarch64_asm.S)

The NTT and invNTT functions are super-optimized using SLOTHY[^SLOTHY].

### x86_64
- ML-KEM Arithmetic:
  * x86_64 forward NTT: [mlkem_ntt_avx2_asm.S](x86_64/mlkem/mlkem_ntt_avx2_asm.S)
  * x86_64 inverse NTT: [mlkem_intt_avx2_asm.S](x86_64/mlkem/mlkem_intt_avx2_asm.S)
  * x86_64 base multiplications: [mlkem_polyvec_basemul_acc_montgomery_cached_k2_avx2_asm.S](x86_64/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k2_avx2_asm.S) [mlkem_polyvec_basemul_acc_montgomery_cached_k3_avx2_asm.S](x86_64/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k3_avx2_asm.S) [mlkem_polyvec_basemul_acc_montgomery_cached_k4_avx2_asm.S](x86_64/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k4_avx2_asm.S)
  * x86_64 modular reduction: [mlkem_reduce_avx2_asm.S](x86_64/mlkem/mlkem_reduce_avx2_asm.S)
  * x86_64 polynomial compression: [mlkem_ntttobytes_avx2_asm.S](x86_64/mlkem/mlkem_ntttobytes_avx2_asm.S) [mlkem_poly_compress_d4_avx2_asm.S](x86_64/mlkem/mlkem_poly_compress_d4_avx2_asm.S) [mlkem_poly_compress_d5_avx2_asm.S](x86_64/mlkem/mlkem_poly_compress_d5_avx2_asm.S) [mlkem_poly_compress_d10_avx2_asm.S](x86_64/mlkem/mlkem_poly_compress_d10_avx2_asm.S) [mlkem_poly_compress_d11_avx2_asm.S](x86_64/mlkem/mlkem_poly_compress_d11_avx2_asm.S)
  * x86_64 rejection sampling: [mlkem_rej_uniform_avx2_asm.S](x86_64/mlkem/mlkem_rej_uniform_avx2_asm.S)
  * x86_64 polynomial deserialization: [mlkem_nttfrombytes_avx2_asm.S](x86_64/mlkem/mlkem_nttfrombytes_avx2_asm.S)
  * x86_64 conversion to Montgomery form: [mlkem_tomont_avx2_asm.S](x86_64/mlkem/mlkem_tomont_avx2_asm.S)
  * x86_64 polynomial unpacking: [mlkem_nttunpack_avx2_asm.S](x86_64/mlkem/mlkem_nttunpack_avx2_asm.S)
  * x86_64 'multiplication cache' computation: [mlkem_poly_mulcache_compute_avx2_asm.S](x86_64/mlkem/mlkem_poly_mulcache_compute_avx2_asm.S)
  * x86_64 polynomial decompression: [mlkem_poly_decompress_d4_avx2_asm.S](x86_64/mlkem/mlkem_poly_decompress_d4_avx2_asm.S) [mlkem_poly_decompress_d5_avx2_asm.S](x86_64/mlkem/mlkem_poly_decompress_d5_avx2_asm.S) [mlkem_poly_decompress_d10_avx2_asm.S](x86_64/mlkem/mlkem_poly_decompress_d10_avx2_asm.S) [mlkem_poly_decompress_d11_avx2_asm.S](x86_64/mlkem/mlkem_poly_decompress_d11_avx2_asm.S)
- FIPS202:
  * 4-fold Keccak-F1600 using AVX2: [keccak_f1600_x4_avx2_asm.S](x86_64/mlkem/keccak_f1600_x4_avx2_asm.S)
  * Keccak-F1600 using AVX-512: [keccak_f1600_x1_avx512_asm.S](x86_64/mlkem/keccak_f1600_x1_avx512_asm.S)
  * 4-fold Keccak-F1600 using AVX-512: [keccak_f1600_x4_avx512_asm.S](x86_64/mlkem/keccak_f1600_x4_avx512_asm.S)

### RV32IM


- ML-KEM Arithmetic:
  * RV32IM forward NTT: [mlkem_ntt_rv32im_asm.S](riscv32/mlkem/mlkem_ntt_rv32im_asm.S)
  * RV32IM inverse NTT: [mlkem_intt_rv32im_asm.S](riscv32/mlkem/mlkem_intt_rv32im_asm.S)
  * RV32IM base multiplications: [mlkem_polyvec_basemul_acc_montgomery_cached_k2_rv32im_asm.S](riscv32/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k2_rv32im_asm.S) [mlkem_polyvec_basemul_acc_montgomery_cached_k3_rv32im_asm.S](riscv32/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k3_rv32im_asm.S) [mlkem_polyvec_basemul_acc_montgomery_cached_k4_rv32im_asm.S](riscv32/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k4_rv32im_asm.S)
  * RV32IM modular reduction: [mlkem_poly_reduce_rv32im_asm.S](riscv32/mlkem/mlkem_poly_reduce_rv32im_asm.S)
  * RV32IM conversion to Montgomery form: [mlkem_poly_tomont_rv32im_asm.S](riscv32/mlkem/mlkem_poly_tomont_rv32im_asm.S)
  * RV32IM 'multiplication cache' computation: [mlkem_poly_mulcache_compute_rv32im_asm.S](riscv32/mlkem/mlkem_poly_mulcache_compute_rv32im_asm.S)

<!--- bibliography --->
[^HYBRID]: Becker, Kannwischer: Hybrid scalar/vector implementations of Keccak and SPHINCS+ on AArch64, [https://eprint.iacr.org/2022/1243](https://eprint.iacr.org/2022/1243)
[^SLOTHY]: Abdulrahman, Becker, Kannwischer, Klein: SLOTHY superoptimizer, [https://github.com/slothy-optimizer/slothy/](https://github.com/slothy-optimizer/slothy/)
