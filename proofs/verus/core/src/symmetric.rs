// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Hash functions in the roles that ML-KEM gives them; mirrors
//! `mlkem/src/symmetric.h`.

use crate::common::Error;
use crate::fips202::fips202::*;
use crate::fips202::fips202x4::*;
use crate::params::*;
#[cfg(verus_only)]
use crate::{
    lemmas::sponge::*,
    specs::{
        fips202::{keccak::*, shake256 as shake256_spec},
        fips203::hash as spec,
    },
};
#[cfg(verus_only)]
use vstd::prelude::*;

/// Runs a FIPS 202 function and maps its failure to
/// [`Error::Fips202Fail`]. The functions in `fips202/` never fail; the
/// `Result` keeps the error paths that a custom implementation needs.
macro_rules! fips202_call {
    ($call:expr) => {
        $call.map_err(|_| Error::Fips202Fail)
    };
}

/// Hash function H, @[FIPS203, 4.1 (Cryptographic Functions)].
#[inline(always)]
#[verus_spec(result =>
    ensures
        result is Ok,
        final(out)@ == spec::H(input@),
)]
pub(crate) fn hash_h(out: &mut [u8; 32], input: &[u8]) -> Result<(), Error> {
    fips202_call!(sha3_256(out, input))
}

/// Hash function G, @[FIPS203, 4.1 (Cryptographic Functions)].
#[inline(always)]
#[verus_spec(result =>
    ensures
        result is Ok,
        (final(out)@.subrange(0, 32), final(out)@.subrange(32, 64)) == spec::G(input@),
)]
pub(crate) fn hash_g(out: &mut [u8; 64], input: &[u8]) -> Result<(), Error> {
    fips202_call!(sha3_512(out, input))
}

/// Hash function J, @[FIPS203, 4.1 (Cryptographic Functions)].
#[inline(always)]
#[verus_spec(result =>
    ensures
        result is Ok,
        final(out)@ == spec::J(input@),
)]
pub(crate) fn hash_j(out: &mut [u8; MLKEM_SYMBYTES], input: &[u8]) -> Result<(), Error> {
    fips202_call!(shake256(out, input))
}

/// PRF function, @[FIPS203, 4.1 (Cryptographic Functions)]. The length of
/// `out` determines eta: it is eta * MLKEM_N / 4.
#[inline(always)]
#[verus_spec(result =>
    ensures
        result is Ok,
        final(out)@ == shake256_spec(input@, old(out)@.len()),
)]
pub(crate) fn prf_eta(out: &mut [u8], input: &[u8; MLKEM_SYMBYTES + 1]) -> Result<(), Error> {
    fips202_call!(shake256(out, input))
}

/// Four-fold batched [`prf_eta`].
#[inline(always)]
#[verus_spec(result =>
    requires
        33 <= INLEN,
    ensures
        result is Ok,
        forall|i: int| 0 <= i < 4 ==> #[trigger] final(out)@[i]@
            == shake256_spec(input@[i]@.subrange(0, 33), OUTLEN as nat),
)]
pub(crate) fn prf_eta_x4<const OUTLEN: usize, const INLEN: usize>(
    out: &mut [[u8; OUTLEN]; 4],
    input: &[[u8; INLEN]; 4],
) -> Result<(), Error> {
    let [out0, out1, out2, out3] = out;
    let [in0, in1, in2, in3] = input;
    fips202_call!(shake256x4(
        out0,
        out1,
        out2,
        out3,
        &in0[..MLKEM_SYMBYTES + 1],
        &in1[..MLKEM_SYMBYTES + 1],
        &in2[..MLKEM_SYMBYTES + 1],
        &in3[..MLKEM_SYMBYTES + 1],
    ))
}

/* XOF function, FIPS203 4.1 */
pub(crate) type XofCtx = Shake128Ctx;
pub(crate) type XofX4Ctx = Shake128x4Ctx;

#[inline(always)]
#[verus_spec(result =>
    ensures
        result is Ok,
        final(ctx)@ == keccak_absorb_once(input@, 168, 0x1f),
)]
pub(crate) fn xof_absorb(ctx: &mut XofCtx, input: &[u8]) -> Result<(), Error> {
    fips202_call!(shake128_absorb_once(ctx, input))
}

#[inline(always)]
#[verus_spec(result =>
    requires
        old(buf)@.len() % 168 == 0,
    ensures
        result is Ok,
        final(ctx)@ == keccak_permute_blocks(old(ctx)@, old(buf)@.len() / 168),
        final(buf)@ == keccak_squeeze_blocks(old(ctx)@, 168, old(buf)@.len() / 168),
)]
pub(crate) fn xof_squeezeblocks(buf: &mut [u8], ctx: &mut XofCtx) -> Result<(), Error> {
    fips202_call!(shake128_squeezeblocks(buf, ctx))
}

#[inline(always)]
#[verus_spec(result =>
    requires
        inbytes <= INLEN,
    ensures
        result is Ok,
        forall|i: int| 0 <= i < 4 ==> #[trigger] final(ctx)@[i]
            == keccak_absorb_once(input@[i]@.subrange(0, inbytes as int), 168, 0x1f),
)]
pub(crate) fn xof_x4_absorb<const INLEN: usize>(
    ctx: &mut XofX4Ctx,
    input: &[[u8; INLEN]; 4],
    inbytes: usize,
) -> Result<(), Error> {
    let [in0, in1, in2, in3] = input;
    fips202_call!(shake128x4_absorb_once(
        ctx,
        &in0[..inbytes],
        &in1[..inbytes],
        &in2[..inbytes],
        &in3[..inbytes],
    ))
}

/// Squeezes `nblocks` blocks into the beginning of each buffer.
#[inline(always)]
#[verus_spec(result =>
    requires
        nblocks * 168 <= BUFLEN,
    ensures
        result is Ok,
        forall|i: int| 0 <= i < 4 ==> #[trigger] final(ctx)@[i]
            == keccak_permute_blocks(old(ctx)@[i], nblocks as nat),
        forall|i: int| 0 <= i < 4 ==> #[trigger] final(buf)@[i]@
            == keccak_squeeze_blocks(old(ctx)@[i], 168, nblocks as nat)
                + old(buf)@[i]@.subrange(nblocks * 168, BUFLEN as int),
)]
pub(crate) fn xof_x4_squeezeblocks<const BUFLEN: usize>(
    buf: &mut [[u8; BUFLEN]; 4],
    nblocks: usize,
    ctx: &mut XofX4Ctx,
) -> Result<(), Error> {
    let [buf0, buf1, buf2, buf3] = buf;
    let outlen = nblocks * XOF_RATE;
    fips202_call!(shake128x4_squeezeblocks(
        &mut buf0[..outlen],
        &mut buf1[..outlen],
        &mut buf2[..outlen],
        &mut buf3[..outlen],
        ctx,
    ))
}

#[verus_verify]
pub(crate) const XOF_RATE: usize = SHAKE128_RATE;
