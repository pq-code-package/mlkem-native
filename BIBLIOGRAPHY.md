[//]: # (SPDX-License-Identifier: CC-BY-4.0)
[//]: # (This file is auto-generated from BIBLIOGRAPHY.yml)
[//]: # (Do not modify it directly)

# Bibliography

This file lists the citations made throughout the mlkem-native 
source code and documentation.

### `AAPCS32`

* Procedure Call Standard for the Arm Architecture (AAPCS32)
* Author(s):
  - Arm Limited
* URL: https://github.com/ARM-software/abi-aa/blob/main/aapcs32/aapcs32.rst
* Referenced from:
  - [test/abicheck/README.md](test/abicheck/README.md)
  - [test/abicheck/armv81m/abicheck_armv81m.c](test/abicheck/armv81m/abicheck_armv81m.c)

### `AAPCS64`

* Procedure Call Standard for the Arm 64-bit Architecture (AAPCS64)
* Author(s):
  - Arm Limited
* URL: https://github.com/ARM-software/abi-aa/blob/main/aapcs64/aapcs64.rst
* Referenced from:
  - [test/abicheck/README.md](test/abicheck/README.md)
  - [test/abicheck/aarch64/abicheck_aarch64.c](test/abicheck/aarch64/abicheck_aarch64.c)

### `ACVP`

* Automated Cryptographic Validation Protocol (ACVP) Server
* Author(s):
  - National Institute of Standards and Technology
* URL: https://github.com/usnistgov/ACVP-Server
* Referenced from:
  - [README.md](README.md)

### `AVX2_NTT`

* Faster AVX2 optimized NTT multiplication for Ring-LWE lattice cryptography.
* Author(s):
  - Gregor Seiler
* URL: https://eprint.iacr.org/2018/039
* Referenced from:
  - [dev/x86_64/src/mlkem_intt_avx2_asm.S](dev/x86_64/src/mlkem_intt_avx2_asm.S)
  - [dev/x86_64/src/mlkem_ntt_avx2_asm.S](dev/x86_64/src/mlkem_ntt_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_intt_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_intt_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_ntt_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_ntt_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_intt_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_intt_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_ntt_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_ntt_avx2_asm.S)

### `ArmARMv8M`

* Armv8-M Architecture Reference Manual (DDI 0553)
* Author(s):
  - Arm Limited
* URL: https://developer.arm.com/documentation/ddi0553/latest/
* Referenced from:
  - [test/abicheck/README.md](test/abicheck/README.md)
  - [test/abicheck/armv81m/abicheck_armv81m.c](test/abicheck/armv81m/abicheck_armv81m.c)

### `CBMC`

* C Bounded Model Checker
* Author(s):
  - Diffblue
  - Amazon Web Services
* URL: https://github.com/diffblue/cbmc
* Referenced from:
  - [README.md](README.md)
  - [SOUNDNESS.md](SOUNDNESS.md)

### `Candle`

* Candle: Formally Verified clone of HOL-Light
* Author(s):
  - Oskar Abrahamsson
  - Magnus O. Myreen
  - Ramana Kumar
  - Thomas Sewell
* URL: https://cakeml.org/candle/
* Referenced from:
  - [SOUNDNESS.md](SOUNDNESS.md)

### `FIPS140_3_IG`

* Implementation Guidance for FIPS 140-3 and the Cryptographic Module Validation Program
* Author(s):
  - National Institute of Standards and Technology
* URL: https://csrc.nist.gov/projects/cryptographic-module-validation-program/fips-140-3-ig-announcements
* Referenced from:
  - [examples/basic_deterministic/mlkem_native/mlkem_native_config.h](examples/basic_deterministic/mlkem_native/mlkem_native_config.h)
  - [examples/bring_your_own_fips202/mlkem_native/mlkem_native_config.h](examples/bring_your_own_fips202/mlkem_native/mlkem_native_config.h)
  - [examples/bring_your_own_fips202_static/mlkem_native/mlkem_native_config.h](examples/bring_your_own_fips202_static/mlkem_native/mlkem_native_config.h)
  - [examples/context_parameter/mlkem_native/mlkem_native_config.h](examples/context_parameter/mlkem_native/mlkem_native_config.h)
  - [examples/custom_backend/mlkem_native/mlkem_native_config.h](examples/custom_backend/mlkem_native/mlkem_native_config.h)
  - [examples/monolithic_build/mlkem_native/mlkem_native_config.h](examples/monolithic_build/mlkem_native/mlkem_native_config.h)
  - [examples/monolithic_build_multilevel/mlkem_native/mlkem_native_config.h](examples/monolithic_build_multilevel/mlkem_native/mlkem_native_config.h)
  - [examples/monolithic_build_multilevel_native/mlkem_native/mlkem_native_config.h](examples/monolithic_build_multilevel_native/mlkem_native/mlkem_native_config.h)
  - [examples/monolithic_build_native/mlkem_native/mlkem_native_config.h](examples/monolithic_build_native/mlkem_native/mlkem_native_config.h)
  - [examples/multilevel_build/mlkem_native/mlkem_native_config.h](examples/multilevel_build/mlkem_native/mlkem_native_config.h)
  - [examples/multilevel_build_native/mlkem_native/mlkem_native_config.h](examples/multilevel_build_native/mlkem_native/mlkem_native_config.h)
  - [integration/liboqs/config_aarch64.h](integration/liboqs/config_aarch64.h)
  - [integration/liboqs/config_c.h](integration/liboqs/config_c.h)
  - [integration/liboqs/config_ppc64le.h](integration/liboqs/config_ppc64le.h)
  - [integration/liboqs/config_x86_64.h](integration/liboqs/config_x86_64.h)
  - [mlkem/mlkem_native.h](mlkem/mlkem_native.h)
  - [mlkem/mlkem_native_config.h](mlkem/mlkem_native_config.h)
  - [mlkem/src/common.h](mlkem/src/common.h)
  - [mlkem/src/kem.c](mlkem/src/kem.c)
  - [proofs/cbmc/mlkem_native_config_cbmc.h](proofs/cbmc/mlkem_native_config_cbmc.h)
  - [rust-bind/mlkem-native-sys/c/mlkem_native_rs_config.h](rust-bind/mlkem-native-sys/c/mlkem_native_rs_config.h)
  - [test/configs/break_pct_config.h](test/configs/break_pct_config.h)
  - [test/configs/custom_heap_alloc_config.h](test/configs/custom_heap_alloc_config.h)
  - [test/configs/custom_memcpy_config.h](test/configs/custom_memcpy_config.h)
  - [test/configs/custom_memset_config.h](test/configs/custom_memset_config.h)
  - [test/configs/custom_native_capability_config_0.h](test/configs/custom_native_capability_config_0.h)
  - [test/configs/custom_native_capability_config_1.h](test/configs/custom_native_capability_config_1.h)
  - [test/configs/custom_native_capability_config_CPUID.h](test/configs/custom_native_capability_config_CPUID.h)
  - [test/configs/custom_native_capability_config_ID_AA64PFR1_EL1.h](test/configs/custom_native_capability_config_ID_AA64PFR1_EL1.h)
  - [test/configs/custom_randombytes_config.h](test/configs/custom_randombytes_config.h)
  - [test/configs/custom_stdlib_config.h](test/configs/custom_stdlib_config.h)
  - [test/configs/custom_zeroize_config.h](test/configs/custom_zeroize_config.h)
  - [test/configs/no_asm_config.h](test/configs/no_asm_config.h)
  - [test/configs/test_alloc_config.h](test/configs/test_alloc_config.h)
  - [test/configs/test_fips202_fail_config.h](test/configs/test_fips202_fail_config.h)

### `FIPS202`

* FIPS202 SHA-3 Standard: Permutation-Based Hash and Extendable-Output Functions
* Author(s):
  - National Institute of Standards and Technology
* URL: https://csrc.nist.gov/pubs/fips/202/final
* Referenced from:
  - [FIPS202.md](FIPS202.md)
  - [README.md](README.md)

### `FIPS203`

* FIPS 203 Module-Lattice-Based Key-Encapsulation Mechanism Standard
* Author(s):
  - National Institute of Standards and Technology
* URL: https://csrc.nist.gov/pubs/fips/203/final
* Referenced from:
  - [API-CONVENTIONS.md](API-CONVENTIONS.md)
  - [README.md](README.md)
  - [SOUNDNESS.md](SOUNDNESS.md)
  - [dev/aarch64_clean/src/mlkem_poly_compress_d10_aarch64_asm.S](dev/aarch64_clean/src/mlkem_poly_compress_d10_aarch64_asm.S)
  - [dev/aarch64_clean/src/mlkem_poly_compress_d11_aarch64_asm.S](dev/aarch64_clean/src/mlkem_poly_compress_d11_aarch64_asm.S)
  - [dev/aarch64_clean/src/mlkem_poly_compress_d4_aarch64_asm.S](dev/aarch64_clean/src/mlkem_poly_compress_d4_aarch64_asm.S)
  - [dev/aarch64_clean/src/mlkem_poly_compress_d5_aarch64_asm.S](dev/aarch64_clean/src/mlkem_poly_compress_d5_aarch64_asm.S)
  - [dev/aarch64_clean/src/mlkem_poly_decompress_d10_aarch64_asm.S](dev/aarch64_clean/src/mlkem_poly_decompress_d10_aarch64_asm.S)
  - [dev/aarch64_clean/src/mlkem_poly_decompress_d11_aarch64_asm.S](dev/aarch64_clean/src/mlkem_poly_decompress_d11_aarch64_asm.S)
  - [dev/aarch64_clean/src/mlkem_poly_decompress_d4_aarch64_asm.S](dev/aarch64_clean/src/mlkem_poly_decompress_d4_aarch64_asm.S)
  - [dev/aarch64_clean/src/mlkem_poly_decompress_d5_aarch64_asm.S](dev/aarch64_clean/src/mlkem_poly_decompress_d5_aarch64_asm.S)
  - [dev/aarch64_clean/src/mlkem_poly_frombytes_aarch64_asm.S](dev/aarch64_clean/src/mlkem_poly_frombytes_aarch64_asm.S)
  - [dev/aarch64_opt/src/mlkem_poly_compress_d10_aarch64_asm.S](dev/aarch64_opt/src/mlkem_poly_compress_d10_aarch64_asm.S)
  - [dev/aarch64_opt/src/mlkem_poly_compress_d11_aarch64_asm.S](dev/aarch64_opt/src/mlkem_poly_compress_d11_aarch64_asm.S)
  - [dev/aarch64_opt/src/mlkem_poly_compress_d4_aarch64_asm.S](dev/aarch64_opt/src/mlkem_poly_compress_d4_aarch64_asm.S)
  - [dev/aarch64_opt/src/mlkem_poly_compress_d5_aarch64_asm.S](dev/aarch64_opt/src/mlkem_poly_compress_d5_aarch64_asm.S)
  - [dev/aarch64_opt/src/mlkem_poly_decompress_d10_aarch64_asm.S](dev/aarch64_opt/src/mlkem_poly_decompress_d10_aarch64_asm.S)
  - [dev/aarch64_opt/src/mlkem_poly_decompress_d11_aarch64_asm.S](dev/aarch64_opt/src/mlkem_poly_decompress_d11_aarch64_asm.S)
  - [dev/aarch64_opt/src/mlkem_poly_decompress_d4_aarch64_asm.S](dev/aarch64_opt/src/mlkem_poly_decompress_d4_aarch64_asm.S)
  - [dev/aarch64_opt/src/mlkem_poly_decompress_d5_aarch64_asm.S](dev/aarch64_opt/src/mlkem_poly_decompress_d5_aarch64_asm.S)
  - [dev/aarch64_opt/src/mlkem_poly_frombytes_aarch64_asm.S](dev/aarch64_opt/src/mlkem_poly_frombytes_aarch64_asm.S)
  - [examples/basic_deterministic/mlkem_native/mlkem_native_config.h](examples/basic_deterministic/mlkem_native/mlkem_native_config.h)
  - [examples/bring_your_own_fips202/mlkem_native/mlkem_native_config.h](examples/bring_your_own_fips202/mlkem_native/mlkem_native_config.h)
  - [examples/bring_your_own_fips202_static/mlkem_native/mlkem_native_config.h](examples/bring_your_own_fips202_static/mlkem_native/mlkem_native_config.h)
  - [examples/context_parameter/mlkem_native/mlkem_native_config.h](examples/context_parameter/mlkem_native/mlkem_native_config.h)
  - [examples/custom_backend/mlkem_native/mlkem_native_config.h](examples/custom_backend/mlkem_native/mlkem_native_config.h)
  - [examples/monolithic_build/mlkem_native/mlkem_native_config.h](examples/monolithic_build/mlkem_native/mlkem_native_config.h)
  - [examples/monolithic_build_multilevel/mlkem_native/mlkem_native_config.h](examples/monolithic_build_multilevel/mlkem_native/mlkem_native_config.h)
  - [examples/monolithic_build_multilevel_native/mlkem_native/mlkem_native_config.h](examples/monolithic_build_multilevel_native/mlkem_native/mlkem_native_config.h)
  - [examples/monolithic_build_native/mlkem_native/mlkem_native_config.h](examples/monolithic_build_native/mlkem_native/mlkem_native_config.h)
  - [examples/multilevel_build/mlkem_native/mlkem_native_config.h](examples/multilevel_build/mlkem_native/mlkem_native_config.h)
  - [examples/multilevel_build_native/mlkem_native/mlkem_native_config.h](examples/multilevel_build_native/mlkem_native/mlkem_native_config.h)
  - [mlkem/mlkem_native.h](mlkem/mlkem_native.h)
  - [mlkem/mlkem_native_config.h](mlkem/mlkem_native_config.h)
  - [mlkem/src/common.h](mlkem/src/common.h)
  - [mlkem/src/compress.c](mlkem/src/compress.c)
  - [mlkem/src/compress.h](mlkem/src/compress.h)
  - [mlkem/src/fips202/fips202.c](mlkem/src/fips202/fips202.c)
  - [mlkem/src/fips202/fips202x4.c](mlkem/src/fips202/fips202x4.c)
  - [mlkem/src/indcpa.c](mlkem/src/indcpa.c)
  - [mlkem/src/indcpa.h](mlkem/src/indcpa.h)
  - [mlkem/src/kem.c](mlkem/src/kem.c)
  - [mlkem/src/kem.h](mlkem/src/kem.h)
  - [mlkem/src/native/api.h](mlkem/src/native/api.h)
  - [mlkem/src/poly.h](mlkem/src/poly.h)
  - [mlkem/src/poly_k.c](mlkem/src/poly_k.c)
  - [mlkem/src/poly_k.h](mlkem/src/poly_k.h)
  - [mlkem/src/sampling.c](mlkem/src/sampling.c)
  - [mlkem/src/sampling.h](mlkem/src/sampling.h)
  - [mlkem/src/symmetric.h](mlkem/src/symmetric.h)
  - [mlkem/src/verify.h](mlkem/src/verify.h)
  - [proofs/cbmc/mlkem_native_config_cbmc.h](proofs/cbmc/mlkem_native_config_cbmc.h)
  - [rust-bind/mlkem-native-sys/c/mlkem_native_rs_config.h](rust-bind/mlkem-native-sys/c/mlkem_native_rs_config.h)
  - [test/configs/break_pct_config.h](test/configs/break_pct_config.h)
  - [test/configs/custom_heap_alloc_config.h](test/configs/custom_heap_alloc_config.h)
  - [test/configs/custom_memcpy_config.h](test/configs/custom_memcpy_config.h)
  - [test/configs/custom_memset_config.h](test/configs/custom_memset_config.h)
  - [test/configs/custom_native_capability_config_0.h](test/configs/custom_native_capability_config_0.h)
  - [test/configs/custom_native_capability_config_1.h](test/configs/custom_native_capability_config_1.h)
  - [test/configs/custom_native_capability_config_CPUID.h](test/configs/custom_native_capability_config_CPUID.h)
  - [test/configs/custom_native_capability_config_ID_AA64PFR1_EL1.h](test/configs/custom_native_capability_config_ID_AA64PFR1_EL1.h)
  - [test/configs/custom_randombytes_config.h](test/configs/custom_randombytes_config.h)
  - [test/configs/custom_stdlib_config.h](test/configs/custom_stdlib_config.h)
  - [test/configs/custom_zeroize_config.h](test/configs/custom_zeroize_config.h)
  - [test/configs/no_asm_config.h](test/configs/no_asm_config.h)
  - [test/configs/test_alloc_config.h](test/configs/test_alloc_config.h)
  - [test/configs/test_fips202_fail_config.h](test/configs/test_fips202_fail_config.h)

### `HOL-Light`

* HOL-Light Theorem Prover
* Author(s):
  - John Harrison
* URL: https://hol-light.github.io/
* Referenced from:
  - [README.md](README.md)
  - [SOUNDNESS.md](SOUNDNESS.md)

### `HOLTrace`

* HOLTrace: A collection of tools for processing traces of a HOL Light session
* Author(s):
  - Daniel J. Bernstein
* URL: https://holtrace.cr.yp.to/
* Referenced from:
  - [SOUNDNESS.md](SOUNDNESS.md)

### `HYBRID`

* Hybrid scalar/vector implementations of Keccak and SPHINCS+ on AArch64
* Author(s):
  - Hanno Becker
  - Matthias J. Kannwischer
* URL: https://eprint.iacr.org/2022/1243
* Referenced from:
  - [dev/fips202/aarch64/auto.h](dev/fips202/aarch64/auto.h)
  - [dev/fips202/aarch64/src/keccak_f1600_x1_v84a_aarch64_asm.S](dev/fips202/aarch64/src/keccak_f1600_x1_v84a_aarch64_asm.S)
  - [dev/fips202/aarch64/src/keccak_f1600_x2_v84a_aarch64_asm.S](dev/fips202/aarch64/src/keccak_f1600_x2_v84a_aarch64_asm.S)
  - [mlkem/src/fips202/native/aarch64/auto.h](mlkem/src/fips202/native/aarch64/auto.h)
  - [mlkem/src/fips202/native/aarch64/src/keccak_f1600_x1_v84a_aarch64_asm.S](mlkem/src/fips202/native/aarch64/src/keccak_f1600_x1_v84a_aarch64_asm.S)
  - [mlkem/src/fips202/native/aarch64/src/keccak_f1600_x2_v84a_aarch64_asm.S](mlkem/src/fips202/native/aarch64/src/keccak_f1600_x2_v84a_aarch64_asm.S)
  - [proofs/hol_light/README.md](proofs/hol_light/README.md)
  - [proofs/hol_light/aarch64/mlkem/keccak_f1600_x1_v84a_aarch64_asm.S](proofs/hol_light/aarch64/mlkem/keccak_f1600_x1_v84a_aarch64_asm.S)
  - [proofs/hol_light/aarch64/mlkem/keccak_f1600_x2_v84a_aarch64_asm.S](proofs/hol_light/aarch64/mlkem/keccak_f1600_x2_v84a_aarch64_asm.S)

### `ImprovedPlantard`

* Yet Another Improvement of Plantard Arithmetic for Faster Kyber on Low-End 32-bit IoT Devices
* Author(s):
  - Junhao Huang
  - Haosong Zhao
  - Jipeng Zhang
  - Wangchen Dai
  - Lu Zhou
  - Ray C. C. Cheung
  - Çetin Kaya Koç
  - Donglong Chen
* URL: https://arxiv.org/abs/2309.00440
* Referenced from:
  - [dev/riscv32/src/mlkem_intt_rv32im_asm.i](dev/riscv32/src/mlkem_intt_rv32im_asm.i)
  - [dev/riscv32/src/mlkem_ntt_rv32im_asm.i](dev/riscv32/src/mlkem_ntt_rv32im_asm.i)
  - [dev/riscv32/src/mlkem_poly_mulcache_compute_rv32im_asm.i](dev/riscv32/src/mlkem_poly_mulcache_compute_rv32im_asm.i)
  - [dev/riscv32/src/mlkem_poly_reduce_rv32im_asm.i](dev/riscv32/src/mlkem_poly_reduce_rv32im_asm.i)
  - [dev/riscv32/src/mlkem_poly_tomont_rv32im_asm.i](dev/riscv32/src/mlkem_poly_tomont_rv32im_asm.i)

### `KyberSlash`

* KyberSlash: Exploiting secret-dependent division timings in Kyber implementations
* Author(s):
  - Daniel J. Bernstein
  - Karthikeyan Bhargavan
  - Shivam Bhasin
  - Anupam Chattopadhyay
  - Tee Kiah Chia
  - Matthias J. Kannwischer
  - Franziskus Kiefer
  - Thales Paiva
  - Prasanna Ravi
  - Goutam Tamvada
* URL: https://kyberslash.cr.yp.to/papers.html
* Referenced from:
  - [README.md](README.md)
  - [nix/valgrind/README.md](nix/valgrind/README.md)

### `NeonNTT`

* Neon NTT: Faster Dilithium, Kyber, and Saber on Cortex-A72 and Apple M1
* Author(s):
  - Hanno Becker
  - Vincent Hwang
  - Matthias J. Kannwischer
  - Bo-Yin Yang
  - Shang-Yi Yang
* URL: https://eprint.iacr.org/2021/986
* Referenced from:
  - [dev/aarch64_clean/README.md](dev/aarch64_clean/README.md)
  - [dev/aarch64_clean/src/mlkem_intt_aarch64_asm.S](dev/aarch64_clean/src/mlkem_intt_aarch64_asm.S)
  - [dev/aarch64_clean/src/mlkem_ntt_aarch64_asm.S](dev/aarch64_clean/src/mlkem_ntt_aarch64_asm.S)
  - [dev/aarch64_clean/src/mlkem_polyvec_basemul_acc_montgomery_cached_k2_aarch64_asm.S](dev/aarch64_clean/src/mlkem_polyvec_basemul_acc_montgomery_cached_k2_aarch64_asm.S)
  - [dev/aarch64_clean/src/mlkem_polyvec_basemul_acc_montgomery_cached_k3_aarch64_asm.S](dev/aarch64_clean/src/mlkem_polyvec_basemul_acc_montgomery_cached_k3_aarch64_asm.S)
  - [dev/aarch64_clean/src/mlkem_polyvec_basemul_acc_montgomery_cached_k4_aarch64_asm.S](dev/aarch64_clean/src/mlkem_polyvec_basemul_acc_montgomery_cached_k4_aarch64_asm.S)
  - [dev/aarch64_opt/README.md](dev/aarch64_opt/README.md)
  - [dev/aarch64_opt/src/mlkem_intt_aarch64_asm.S](dev/aarch64_opt/src/mlkem_intt_aarch64_asm.S)
  - [dev/aarch64_opt/src/mlkem_ntt_aarch64_asm.S](dev/aarch64_opt/src/mlkem_ntt_aarch64_asm.S)
  - [dev/aarch64_opt/src/mlkem_polyvec_basemul_acc_montgomery_cached_k2_aarch64_asm.S](dev/aarch64_opt/src/mlkem_polyvec_basemul_acc_montgomery_cached_k2_aarch64_asm.S)
  - [dev/aarch64_opt/src/mlkem_polyvec_basemul_acc_montgomery_cached_k3_aarch64_asm.S](dev/aarch64_opt/src/mlkem_polyvec_basemul_acc_montgomery_cached_k3_aarch64_asm.S)
  - [dev/aarch64_opt/src/mlkem_polyvec_basemul_acc_montgomery_cached_k4_aarch64_asm.S](dev/aarch64_opt/src/mlkem_polyvec_basemul_acc_montgomery_cached_k4_aarch64_asm.S)
  - [mlkem/src/native/aarch64/README.md](mlkem/src/native/aarch64/README.md)
  - [mlkem/src/native/aarch64/src/mlkem_intt_aarch64_asm.S](mlkem/src/native/aarch64/src/mlkem_intt_aarch64_asm.S)
  - [mlkem/src/native/aarch64/src/mlkem_ntt_aarch64_asm.S](mlkem/src/native/aarch64/src/mlkem_ntt_aarch64_asm.S)
  - [mlkem/src/native/aarch64/src/mlkem_polyvec_basemul_acc_montgomery_cached_k2_aarch64_asm.S](mlkem/src/native/aarch64/src/mlkem_polyvec_basemul_acc_montgomery_cached_k2_aarch64_asm.S)
  - [mlkem/src/native/aarch64/src/mlkem_polyvec_basemul_acc_montgomery_cached_k3_aarch64_asm.S](mlkem/src/native/aarch64/src/mlkem_polyvec_basemul_acc_montgomery_cached_k3_aarch64_asm.S)
  - [mlkem/src/native/aarch64/src/mlkem_polyvec_basemul_acc_montgomery_cached_k4_aarch64_asm.S](mlkem/src/native/aarch64/src/mlkem_polyvec_basemul_acc_montgomery_cached_k4_aarch64_asm.S)
  - [mlkem/src/poly.c](mlkem/src/poly.c)
  - [mlkem/src/poly_k.c](mlkem/src/poly_k.c)
  - [proofs/hol_light/aarch64/mlkem/mlkem_intt_aarch64_asm.S](proofs/hol_light/aarch64/mlkem/mlkem_intt_aarch64_asm.S)
  - [proofs/hol_light/aarch64/mlkem/mlkem_ntt_aarch64_asm.S](proofs/hol_light/aarch64/mlkem/mlkem_ntt_aarch64_asm.S)
  - [proofs/hol_light/aarch64/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k2_aarch64_asm.S](proofs/hol_light/aarch64/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k2_aarch64_asm.S)
  - [proofs/hol_light/aarch64/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k3_aarch64_asm.S](proofs/hol_light/aarch64/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k3_aarch64_asm.S)
  - [proofs/hol_light/aarch64/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k4_aarch64_asm.S](proofs/hol_light/aarch64/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k4_aarch64_asm.S)

### `PPC64ELFv2`

* 64-Bit ELFv2 ABI Specification — Power Architecture
* Author(s):
  - OpenPOWER Foundation
* URL: https://openpowerfoundation.org/specifications/64bitelfabi/
* Referenced from:
  - [test/abicheck/README.md](test/abicheck/README.md)
  - [test/abicheck/ppc64le/abicheck_ppc64le.c](test/abicheck/ppc64le/abicheck_ppc64le.c)

### `Plantard21`

* Efficient Word Size Modular Arithmetic
* Author(s):
  - Thomas Plantard
* URL: https://doi.org/10.1109/TETC.2021.3073475
* Referenced from:
  - [dev/riscv32/src/mlkem_intt_rv32im_asm.i](dev/riscv32/src/mlkem_intt_rv32im_asm.i)
  - [dev/riscv32/src/mlkem_ntt_rv32im_asm.i](dev/riscv32/src/mlkem_ntt_rv32im_asm.i)
  - [dev/riscv32/src/mlkem_poly_mulcache_compute_rv32im_asm.i](dev/riscv32/src/mlkem_poly_mulcache_compute_rv32im_asm.i)
  - [dev/riscv32/src/mlkem_poly_reduce_rv32im_asm.i](dev/riscv32/src/mlkem_poly_reduce_rv32im_asm.i)
  - [dev/riscv32/src/mlkem_poly_tomont_rv32im_asm.i](dev/riscv32/src/mlkem_poly_tomont_rv32im_asm.i)

### `REF`

* CRYSTALS-Kyber C reference implementation
* Author(s):
  - Joppe Bos
  - Léo Ducas
  - Eike Kiltz
  - Tancrède Lepoint
  - Vadim Lyubashevsky
  - John Schanck
  - Peter Schwabe
  - Gregor Seiler
  - Damien Stehlé
* URL: https://github.com/pq-crystals/kyber/tree/main/ref
* Referenced from:
  - [README.md](README.md)
  - [REFERENCE.md](REFERENCE.md)
  - [mlkem/src/compress.c](mlkem/src/compress.c)
  - [mlkem/src/compress.h](mlkem/src/compress.h)
  - [mlkem/src/indcpa.c](mlkem/src/indcpa.c)
  - [mlkem/src/kem.c](mlkem/src/kem.c)
  - [mlkem/src/kem.h](mlkem/src/kem.h)
  - [mlkem/src/poly.c](mlkem/src/poly.c)
  - [mlkem/src/poly_k.c](mlkem/src/poly_k.c)
  - [mlkem/src/sampling.c](mlkem/src/sampling.c)
  - [mlkem/src/verify.h](mlkem/src/verify.h)

### `REF_AVX2`

* CRYSTALS-Kyber optimized AVX2 implementation
* Author(s):
  - Joppe Bos
  - Léo Ducas
  - Eike Kiltz
  - Tancrède Lepoint
  - Vadim Lyubashevsky
  - John Schanck
  - Peter Schwabe
  - Gregor Seiler
  - Damien Stehlé
* URL: https://github.com/pq-crystals/kyber/tree/main/avx2
* Referenced from:
  - [dev/x86_64/README.md](dev/x86_64/README.md)
  - [dev/x86_64/src/mlkem_intt_avx2_asm.S](dev/x86_64/src/mlkem_intt_avx2_asm.S)
  - [dev/x86_64/src/mlkem_ntt_avx2_asm.S](dev/x86_64/src/mlkem_ntt_avx2_asm.S)
  - [dev/x86_64/src/mlkem_nttfrombytes_avx2_asm.S](dev/x86_64/src/mlkem_nttfrombytes_avx2_asm.S)
  - [dev/x86_64/src/mlkem_ntttobytes_avx2_asm.S](dev/x86_64/src/mlkem_ntttobytes_avx2_asm.S)
  - [dev/x86_64/src/mlkem_nttunpack_avx2_asm.S](dev/x86_64/src/mlkem_nttunpack_avx2_asm.S)
  - [dev/x86_64/src/mlkem_poly_compress_d10_avx2_asm.S](dev/x86_64/src/mlkem_poly_compress_d10_avx2_asm.S)
  - [dev/x86_64/src/mlkem_poly_compress_d11_avx2_asm.S](dev/x86_64/src/mlkem_poly_compress_d11_avx2_asm.S)
  - [dev/x86_64/src/mlkem_poly_compress_d4_avx2_asm.S](dev/x86_64/src/mlkem_poly_compress_d4_avx2_asm.S)
  - [dev/x86_64/src/mlkem_poly_compress_d5_avx2_asm.S](dev/x86_64/src/mlkem_poly_compress_d5_avx2_asm.S)
  - [dev/x86_64/src/mlkem_poly_decompress_d10_avx2_asm.S](dev/x86_64/src/mlkem_poly_decompress_d10_avx2_asm.S)
  - [dev/x86_64/src/mlkem_poly_decompress_d11_avx2_asm.S](dev/x86_64/src/mlkem_poly_decompress_d11_avx2_asm.S)
  - [dev/x86_64/src/mlkem_poly_decompress_d4_avx2_asm.S](dev/x86_64/src/mlkem_poly_decompress_d4_avx2_asm.S)
  - [dev/x86_64/src/mlkem_poly_decompress_d5_avx2_asm.S](dev/x86_64/src/mlkem_poly_decompress_d5_avx2_asm.S)
  - [dev/x86_64/src/mlkem_reduce_avx2_asm.S](dev/x86_64/src/mlkem_reduce_avx2_asm.S)
  - [dev/x86_64/src/mlkem_tomont_avx2_asm.S](dev/x86_64/src/mlkem_tomont_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_intt_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_intt_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_ntt_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_ntt_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_nttfrombytes_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_nttfrombytes_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_ntttobytes_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_ntttobytes_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_nttunpack_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_nttunpack_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_poly_compress_d10_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_poly_compress_d10_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_poly_compress_d11_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_poly_compress_d11_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_poly_compress_d4_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_poly_compress_d4_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_poly_compress_d5_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_poly_compress_d5_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_poly_decompress_d10_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_poly_decompress_d10_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_poly_decompress_d11_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_poly_decompress_d11_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_poly_decompress_d4_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_poly_decompress_d4_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_poly_decompress_d5_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_poly_decompress_d5_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_reduce_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_reduce_avx2_asm.S)
  - [mlkem/src/native/x86_64/src/mlkem_tomont_avx2_asm.S](mlkem/src/native/x86_64/src/mlkem_tomont_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_intt_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_intt_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_ntt_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_ntt_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_nttfrombytes_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_nttfrombytes_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_ntttobytes_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_ntttobytes_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_nttunpack_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_nttunpack_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_poly_compress_d10_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_poly_compress_d10_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_poly_compress_d11_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_poly_compress_d11_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_poly_compress_d4_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_poly_compress_d4_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_poly_compress_d5_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_poly_compress_d5_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_poly_decompress_d10_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_poly_decompress_d10_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_poly_decompress_d11_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_poly_decompress_d11_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_poly_decompress_d4_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_poly_decompress_d4_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_poly_decompress_d5_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_poly_decompress_d5_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_reduce_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_reduce_avx2_asm.S)
  - [proofs/hol_light/x86_64/mlkem/mlkem_tomont_avx2_asm.S](proofs/hol_light/x86_64/mlkem/mlkem_tomont_avx2_asm.S)

### `SLOTHY`

* SLOTHY superoptimizer
* Author(s):
  - Amin Abdulrahman
  - Hanno Becker
  - Matthias J. Kannwischer
  - Fabien Klein
* URL: https://github.com/slothy-optimizer/slothy/
* Referenced from:
  - [dev/README.md](dev/README.md)
  - [proofs/hol_light/README.md](proofs/hol_light/README.md)

### `SLOTHY_Paper`

* Fast and Clean: Auditable high-performance assembly via constraint solving
* Author(s):
  - Amin Abdulrahman
  - Hanno Becker
  - Matthias J. Kannwischer
  - Fabien Klein
* URL: https://eprint.iacr.org/2022/1303
* Referenced from:
  - [README.md](README.md)
  - [dev/README.md](dev/README.md)
  - [dev/aarch64_clean/README.md](dev/aarch64_clean/README.md)
  - [dev/aarch64_clean/src/mlkem_intt_aarch64_asm.S](dev/aarch64_clean/src/mlkem_intt_aarch64_asm.S)
  - [dev/aarch64_clean/src/mlkem_ntt_aarch64_asm.S](dev/aarch64_clean/src/mlkem_ntt_aarch64_asm.S)
  - [dev/aarch64_opt/README.md](dev/aarch64_opt/README.md)
  - [dev/aarch64_opt/src/mlkem_intt_aarch64_asm.S](dev/aarch64_opt/src/mlkem_intt_aarch64_asm.S)
  - [dev/aarch64_opt/src/mlkem_ntt_aarch64_asm.S](dev/aarch64_opt/src/mlkem_ntt_aarch64_asm.S)
  - [mlkem/src/native/aarch64/README.md](mlkem/src/native/aarch64/README.md)
  - [mlkem/src/native/aarch64/src/mlkem_intt_aarch64_asm.S](mlkem/src/native/aarch64/src/mlkem_intt_aarch64_asm.S)
  - [mlkem/src/native/aarch64/src/mlkem_ntt_aarch64_asm.S](mlkem/src/native/aarch64/src/mlkem_ntt_aarch64_asm.S)
  - [proofs/hol_light/aarch64/mlkem/mlkem_intt_aarch64_asm.S](proofs/hol_light/aarch64/mlkem/mlkem_intt_aarch64_asm.S)
  - [proofs/hol_light/aarch64/mlkem/mlkem_ntt_aarch64_asm.S](proofs/hol_light/aarch64/mlkem/mlkem_ntt_aarch64_asm.S)

### `SysVAMD64`

* System V Application Binary Interface — AMD64 Architecture Processor Supplement
* Author(s):
  - Michael Matz
  - Jan Hubička
  - Andreas Jaeger
  - Mark Mitchell
* URL: https://gitlab.com/x86-psABIs/x86-64-ABI
* Referenced from:
  - [test/abicheck/README.md](test/abicheck/README.md)
  - [test/abicheck/x86_64/abicheck_x86_64.c](test/abicheck/x86_64/abicheck_x86_64.c)

### `clangover`

* clangover
* Author(s):
  - Antoon Purnal
* URL: https://github.com/antoonpurnal/clangover
* Referenced from:
  - [README.md](README.md)

### `libmceliece`

* libmceliece implementation of Classic McEliece
* Author(s):
  - Daniel J. Bernstein
  - Tung Chou
* URL: https://lib.mceliece.org/
* Referenced from:
  - [mlkem/src/verify.h](mlkem/src/verify.h)

### `m1cycles`

* Cycle counting on Apple M1
* Author(s):
  - Dougall Johnson
* URL: https://gist.github.com/dougallj/5bafb113492047c865c0c8cfbc930155#file-m1_robsize-c-L390
* Referenced from:
  - [test/hal/hal.c](test/hal/hal.c)

### `mupq`

* Common files for pqm4, pqm3, pqriscv
* Author(s):
  - Matthias J. Kannwischer
  - Richard Petri
  - Joost Rijneveld
  - Peter Schwabe
  - Ko Stoffelen
* URL: https://github.com/mupq/mupq
* Referenced from:
  - [mlkem/src/fips202/fips202.c](mlkem/src/fips202/fips202.c)
  - [mlkem/src/fips202/keccakf1600.c](mlkem/src/fips202/keccakf1600.c)

### `optblocker`

* PQC forum post on opt-blockers using volatile globals
* Author(s):
  - Daniel J. Bernstein
* URL: https://groups.google.com/a/list.nist.gov/g/pqc-forum/c/hqbtIGFKIpU/m/H14H0wOlBgAJ
* Referenced from:
  - [mlkem/src/verify.h](mlkem/src/verify.h)

### `s2n-bignum`

* s2n-bignum: Library of formally verified assembly kernels in HOL-Light
* Author(s):
  - Amazon Web Services
* URL: https://github.com/awslabs/s2n-bignum/
* Referenced from:
  - [SOUNDNESS.md](SOUNDNESS.md)

### `s2n-bignum-soundness`

* s2n-bignum soundness documentation
* Author(s):
  - Amazon Web Services
* URL: https://github.com/awslabs/s2n-bignum/blob/main/SOUNDNESS.md
* Referenced from:
  - [SOUNDNESS.md](SOUNDNESS.md)

### `supercop`

* SUPERCOP benchmarking framework
* Author(s):
  - Daniel J. Bernstein
* URL: http://bench.cr.yp.to/supercop.html
* Referenced from:
  - [mlkem/src/fips202/fips202.c](mlkem/src/fips202/fips202.c)
  - [mlkem/src/fips202/keccakf1600.c](mlkem/src/fips202/keccakf1600.c)

### `surf`

* SURF: Simple Unpredictable Random Function
* Author(s):
  - Daniel J. Bernstein
* URL: https://cr.yp.to/papers.html#surf
* Referenced from:
  - [test/notrandombytes/notrandombytes.c](test/notrandombytes/notrandombytes.c)
  - [test/notrandombytes/notrandombytes.h](test/notrandombytes/notrandombytes.h)

### `tiny_sha3`

* tiny_sha3
* Author(s):
  - Markku-Juhani O. Saarinen
* URL: https://github.com/mjosaarinen/tiny_sha3
* Referenced from:
  - [README.md](README.md)
  - [examples/bring_your_own_fips202/README.md](examples/bring_your_own_fips202/README.md)
  - [examples/bring_your_own_fips202/custom_fips202/README.md](examples/bring_your_own_fips202/custom_fips202/README.md)
  - [examples/bring_your_own_fips202_static/README.md](examples/bring_your_own_fips202_static/README.md)
  - [examples/bring_your_own_fips202_static/custom_fips202/README.md](examples/bring_your_own_fips202_static/custom_fips202/README.md)
  - [examples/custom_backend/README.md](examples/custom_backend/README.md)

### `tweetfips`

* 'tweetfips202' FIPS202 implementation
* Author(s):
  - Gilles Van Assche
  - Daniel J. Bernstein
  - Peter Schwabe
* URL: https://keccak.team/2015/tweetfips202.html
* Referenced from:
  - [mlkem/src/fips202/fips202.c](mlkem/src/fips202/fips202.c)
  - [mlkem/src/fips202/keccakf1600.c](mlkem/src/fips202/keccakf1600.c)

### `wycheproof`

* Project Wycheproof
* Author(s):
  - Community Cryptography Specification Project
* URL: https://github.com/C2SP/wycheproof
* Referenced from:
  - [README.md](README.md)
  - [SOUNDNESS.md](SOUNDNESS.md)
