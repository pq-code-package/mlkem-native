[//]: # (SPDX-License-Identifier: CC-BY-4.0)

# RV32IM arithmetic backend

This directory contains the ML-KEM arithmetic backend for 32-bit RISC-V
implementations supporting the base integer and multiply extensions
(`RV32IM`) with the ILP32, ILP32F, and ILP32D family of ABIs.

The backend replaces the forward NTT, inverse NTT, polynomial reduction,
conversion to Montgomery form, multiplication-cache computation, base
multiplication, and rejection sampling. When native arithmetic is enabled,
`fastmul.h` is selected by default on RV32IM targets.

All hand-maintained code lives here. `scripts/autogen` preprocesses and
simplifies the assembly into `mlkem/src/native/rv32im/` and regenerates the
monolithic sources. Generated copies must not be edited directly.

The NTT, inverse NTT, reduction, conversion to Montgomery form and
multiplication cache use Plantard multiplication by constants
([Plantard21](https://doi.org/10.1109/TETC.2021.3073475),
[ImprovedPlantard](https://arxiv.org/abs/2309.00440)), which needs one
32-bit constant per twiddle and yields representatives of absolute value at
most `(q+1)/2`. The base multiplication accumulates in 32 bits and scales by
`2^-16` with a Barrett multiplication.

The kernels also multiply by `q` with RV32M: a `mulh` by `q*2^16` in the
Plantard multiplications and a low `mul` in the Barrett multiplication, so
`fastmul.h` targets cores with a fast multiplier.

Constant-time use requires the target's 32-bit multiplier to execute RV32M
`mul` and `mulh` with data-independent latency. RV32IM does not
architecturally guarantee this property, so integrators must establish it for
the selected core.

The assembly uses only integer registers, so it follows the integer calling
convention shared by ILP32, ILP32F, and ILP32D. Generation checks the source
as RV32IM/ILP32; linked tests inherit the target toolchain's compatible ABI.

There is no separate `_opt` source tree. The sources document their transform
schedule, modular arithmetic, and concrete bounds inline. HOL-Light proves
functional correctness, memory safety, and secret-independent execution,
except that `rej_uniform` has no secret-independent execution proof because
its input is public. The timing result assumes that `mul` and `mulh` have
data-independent latency on the selected core. CBMC checks the C wrappers
against the same arithmetic bounds and caller-visible memory footprint.
