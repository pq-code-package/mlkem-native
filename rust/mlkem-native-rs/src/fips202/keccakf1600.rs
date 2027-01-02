// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Keccak-f[1600] and access to its state; mirrors
//! `mlkem/src/fips202/keccakf1600.c`.

/* Based on the CC0 implementation from @[mupq] and the public domain
 * implementation @[supercop, crypto_hash/keccakc512/simple/]
 * by Ronny Van Keer, and the public domain @[tweetfips] implementation. */

use super::native::*;

pub(crate) const KECCAK_LANES: usize = 25;
pub(crate) const KECCAK_WAY: usize = 4;

const KECCAK_NROUNDS: usize = 24;

#[inline(always)]
fn keccak_rol(a: u64, offset: u32) -> u64 {
    a.rotate_left(offset)
}

/* C treats the state as an array of bytes on little-endian targets, and has
 * the last loop of each function for others. Safe Rust has no such view, so
 * handle whole lanes first, which works for both. */

/// Copies `data.len()` bytes from the state, from byte `offset` on.
pub(crate) fn keccakf1600_extract_bytes(
    state: &[u64; KECCAK_LANES],
    data: &mut [u8],
    offset: usize,
) {
    let mut start = 0;
    if offset == 0 {
        let mut lane = 0;
        while lane < KECCAK_LANES && data.len() - start >= 8 {
            data[start..start + 8].copy_from_slice(&state[lane].to_le_bytes());
            start += 8;
            lane += 1;
        }
    }

    for i in start..data.len() {
        data[i] = ((state[(offset + i) >> 3] >> (8 * ((offset + i) & 0x07))) & 0xFF) as u8;
    }
}

/// XORs `data.len()` bytes into the state, from byte `offset` on.
pub(crate) fn keccakf1600_xor_bytes(state: &mut [u64; KECCAK_LANES], data: &[u8], offset: usize) {
    let mut start = 0;
    if offset == 0 {
        let mut rest = data;
        let mut lane = 0;
        while lane < KECCAK_LANES && rest.len() >= 8 {
            state[lane] ^= u64::from_le_bytes(*rest.first_chunk().unwrap());
            rest = &rest[8..];
            lane += 1;
        }
        start = 8 * lane;
    }

    for i in start..data.len() {
        state[(offset + i) >> 3] ^= u64::from(data[i]) << (8 * ((offset + i) & 0x07));
    }
}

fn keccakf1600x4_extract_bytes_c(
    state: &[[u64; KECCAK_LANES]; KECCAK_WAY],
    data0: &mut [u8],
    data1: &mut [u8],
    data2: &mut [u8],
    data3: &mut [u8],
    offset: usize,
) {
    keccakf1600_extract_bytes(&state[0], data0, offset);
    keccakf1600_extract_bytes(&state[1], data1, offset);
    keccakf1600_extract_bytes(&state[2], data2, offset);
    keccakf1600_extract_bytes(&state[3], data3, offset);
}

/// Four-fold batched [`keccakf1600_extract_bytes`]; the outputs must have the
/// same length.
pub(crate) fn keccakf1600x4_extract_bytes(
    state: &mut [[u64; KECCAK_LANES]; KECCAK_WAY],
    data0: &mut [u8],
    data1: &mut [u8],
    data2: &mut [u8],
    data3: &mut [u8],
    offset: usize,
) {
    if keccakf1600_extract_bytes_x4_native(state, data0, data1, data2, data3, offset)
        == NativeResult::Success
    {
        return;
    }

    keccakf1600x4_extract_bytes_c(state, data0, data1, data2, data3, offset);
}

fn keccakf1600x4_xor_bytes_c(
    state: &mut [[u64; KECCAK_LANES]; KECCAK_WAY],
    data0: &[u8],
    data1: &[u8],
    data2: &[u8],
    data3: &[u8],
    offset: usize,
) {
    keccakf1600_xor_bytes(&mut state[0], data0, offset);
    keccakf1600_xor_bytes(&mut state[1], data1, offset);
    keccakf1600_xor_bytes(&mut state[2], data2, offset);
    keccakf1600_xor_bytes(&mut state[3], data3, offset);
}

/// Four-fold batched [`keccakf1600_xor_bytes`]; the inputs must have the same
/// length.
pub(crate) fn keccakf1600x4_xor_bytes(
    state: &mut [[u64; KECCAK_LANES]; KECCAK_WAY],
    data0: &[u8],
    data1: &[u8],
    data2: &[u8],
    data3: &[u8],
    offset: usize,
) {
    if keccakf1600_xor_bytes_x4_native(state, data0, data1, data2, data3, offset)
        == NativeResult::Success
    {
        return;
    }

    keccakf1600x4_xor_bytes_c(state, data0, data1, data2, data3, offset);
}

/// Four-fold batched Keccak-f\[1600\], in place.
pub(crate) fn keccakf1600x4_permute(state: &mut [[u64; KECCAK_LANES]; KECCAK_WAY]) {
    if keccak_f1600_x4_native(state) == NativeResult::Success {
        return;
    }

    keccakf1600_permute(&mut state[0]);
    keccakf1600_permute(&mut state[1]);
    keccakf1600_permute(&mut state[2]);
    keccakf1600_permute(&mut state[3]);
}

const KECCAKF_ROUND_CONSTANTS: [u64; KECCAK_NROUNDS] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

#[allow(non_snake_case)]
pub(crate) fn keccakf1600_permute_c(state: &mut [u64; KECCAK_LANES]) {
    let (mut Aba, mut Abe, mut Abi, mut Abo, mut Abu): (u64, u64, u64, u64, u64);
    let (mut Aga, mut Age, mut Agi, mut Ago, mut Agu): (u64, u64, u64, u64, u64);
    let (mut Aka, mut Ake, mut Aki, mut Ako, mut Aku): (u64, u64, u64, u64, u64);
    let (mut Ama, mut Ame, mut Ami, mut Amo, mut Amu): (u64, u64, u64, u64, u64);
    let (mut Asa, mut Ase, mut Asi, mut Aso, mut Asu): (u64, u64, u64, u64, u64);
    let (mut BCa, mut BCe, mut BCi, mut BCo, mut BCu): (u64, u64, u64, u64, u64);
    let (mut Da, mut De, mut Di, mut Do, mut Du): (u64, u64, u64, u64, u64);
    let (mut Eba, mut Ebe, mut Ebi, mut Ebo, mut Ebu): (u64, u64, u64, u64, u64);
    let (mut Ega, mut Ege, mut Egi, mut Ego, mut Egu): (u64, u64, u64, u64, u64);
    let (mut Eka, mut Eke, mut Eki, mut Eko, mut Eku): (u64, u64, u64, u64, u64);
    let (mut Ema, mut Eme, mut Emi, mut Emo, mut Emu): (u64, u64, u64, u64, u64);
    let (mut Esa, mut Ese, mut Esi, mut Eso, mut Esu): (u64, u64, u64, u64, u64);

    /* copyFromState(A, state) */
    Aba = state[0];
    Abe = state[1];
    Abi = state[2];
    Abo = state[3];
    Abu = state[4];
    Aga = state[5];
    Age = state[6];
    Agi = state[7];
    Ago = state[8];
    Agu = state[9];
    Aka = state[10];
    Ake = state[11];
    Aki = state[12];
    Ako = state[13];
    Aku = state[14];
    Ama = state[15];
    Ame = state[16];
    Ami = state[17];
    Amo = state[18];
    Amu = state[19];
    Asa = state[20];
    Ase = state[21];
    Asi = state[22];
    Aso = state[23];
    Asu = state[24];

    let mut round = 0;
    while round < KECCAK_NROUNDS {
        /* prepareTheta */
        BCa = Aba ^ Aga ^ Aka ^ Ama ^ Asa;
        BCe = Abe ^ Age ^ Ake ^ Ame ^ Ase;
        BCi = Abi ^ Agi ^ Aki ^ Ami ^ Asi;
        BCo = Abo ^ Ago ^ Ako ^ Amo ^ Aso;
        BCu = Abu ^ Agu ^ Aku ^ Amu ^ Asu;

        /* thetaRhoPiChiIotaPrepareTheta(round, A, E) */
        Da = BCu ^ keccak_rol(BCe, 1);
        De = BCa ^ keccak_rol(BCi, 1);
        Di = BCe ^ keccak_rol(BCo, 1);
        Do = BCi ^ keccak_rol(BCu, 1);
        Du = BCo ^ keccak_rol(BCa, 1);

        Aba ^= Da;
        BCa = Aba;
        Age ^= De;
        BCe = keccak_rol(Age, 44);
        Aki ^= Di;
        BCi = keccak_rol(Aki, 43);
        Amo ^= Do;
        BCo = keccak_rol(Amo, 21);
        Asu ^= Du;
        BCu = keccak_rol(Asu, 14);
        Eba = BCa ^ ((!BCe) & BCi);
        Eba ^= KECCAKF_ROUND_CONSTANTS[round];
        Ebe = BCe ^ ((!BCi) & BCo);
        Ebi = BCi ^ ((!BCo) & BCu);
        Ebo = BCo ^ ((!BCu) & BCa);
        Ebu = BCu ^ ((!BCa) & BCe);

        Abo ^= Do;
        BCa = keccak_rol(Abo, 28);
        Agu ^= Du;
        BCe = keccak_rol(Agu, 20);
        Aka ^= Da;
        BCi = keccak_rol(Aka, 3);
        Ame ^= De;
        BCo = keccak_rol(Ame, 45);
        Asi ^= Di;
        BCu = keccak_rol(Asi, 61);
        Ega = BCa ^ ((!BCe) & BCi);
        Ege = BCe ^ ((!BCi) & BCo);
        Egi = BCi ^ ((!BCo) & BCu);
        Ego = BCo ^ ((!BCu) & BCa);
        Egu = BCu ^ ((!BCa) & BCe);

        Abe ^= De;
        BCa = keccak_rol(Abe, 1);
        Agi ^= Di;
        BCe = keccak_rol(Agi, 6);
        Ako ^= Do;
        BCi = keccak_rol(Ako, 25);
        Amu ^= Du;
        BCo = keccak_rol(Amu, 8);
        Asa ^= Da;
        BCu = keccak_rol(Asa, 18);
        Eka = BCa ^ ((!BCe) & BCi);
        Eke = BCe ^ ((!BCi) & BCo);
        Eki = BCi ^ ((!BCo) & BCu);
        Eko = BCo ^ ((!BCu) & BCa);
        Eku = BCu ^ ((!BCa) & BCe);

        Abu ^= Du;
        BCa = keccak_rol(Abu, 27);
        Aga ^= Da;
        BCe = keccak_rol(Aga, 36);
        Ake ^= De;
        BCi = keccak_rol(Ake, 10);
        Ami ^= Di;
        BCo = keccak_rol(Ami, 15);
        Aso ^= Do;
        BCu = keccak_rol(Aso, 56);
        Ema = BCa ^ ((!BCe) & BCi);
        Eme = BCe ^ ((!BCi) & BCo);
        Emi = BCi ^ ((!BCo) & BCu);
        Emo = BCo ^ ((!BCu) & BCa);
        Emu = BCu ^ ((!BCa) & BCe);

        Abi ^= Di;
        BCa = keccak_rol(Abi, 62);
        Ago ^= Do;
        BCe = keccak_rol(Ago, 55);
        Aku ^= Du;
        BCi = keccak_rol(Aku, 39);
        Ama ^= Da;
        BCo = keccak_rol(Ama, 41);
        Ase ^= De;
        BCu = keccak_rol(Ase, 2);
        Esa = BCa ^ ((!BCe) & BCi);
        Ese = BCe ^ ((!BCi) & BCo);
        Esi = BCi ^ ((!BCo) & BCu);
        Eso = BCo ^ ((!BCu) & BCa);
        Esu = BCu ^ ((!BCa) & BCe);

        /* prepareTheta */
        BCa = Eba ^ Ega ^ Eka ^ Ema ^ Esa;
        BCe = Ebe ^ Ege ^ Eke ^ Eme ^ Ese;
        BCi = Ebi ^ Egi ^ Eki ^ Emi ^ Esi;
        BCo = Ebo ^ Ego ^ Eko ^ Emo ^ Eso;
        BCu = Ebu ^ Egu ^ Eku ^ Emu ^ Esu;

        /* thetaRhoPiChiIotaPrepareTheta(round+1, E, A) */
        Da = BCu ^ keccak_rol(BCe, 1);
        De = BCa ^ keccak_rol(BCi, 1);
        Di = BCe ^ keccak_rol(BCo, 1);
        Do = BCi ^ keccak_rol(BCu, 1);
        Du = BCo ^ keccak_rol(BCa, 1);

        Eba ^= Da;
        BCa = Eba;
        Ege ^= De;
        BCe = keccak_rol(Ege, 44);
        Eki ^= Di;
        BCi = keccak_rol(Eki, 43);
        Emo ^= Do;
        BCo = keccak_rol(Emo, 21);
        Esu ^= Du;
        BCu = keccak_rol(Esu, 14);
        Aba = BCa ^ ((!BCe) & BCi);
        Aba ^= KECCAKF_ROUND_CONSTANTS[round + 1];
        Abe = BCe ^ ((!BCi) & BCo);
        Abi = BCi ^ ((!BCo) & BCu);
        Abo = BCo ^ ((!BCu) & BCa);
        Abu = BCu ^ ((!BCa) & BCe);

        Ebo ^= Do;
        BCa = keccak_rol(Ebo, 28);
        Egu ^= Du;
        BCe = keccak_rol(Egu, 20);
        Eka ^= Da;
        BCi = keccak_rol(Eka, 3);
        Eme ^= De;
        BCo = keccak_rol(Eme, 45);
        Esi ^= Di;
        BCu = keccak_rol(Esi, 61);
        Aga = BCa ^ ((!BCe) & BCi);
        Age = BCe ^ ((!BCi) & BCo);
        Agi = BCi ^ ((!BCo) & BCu);
        Ago = BCo ^ ((!BCu) & BCa);
        Agu = BCu ^ ((!BCa) & BCe);

        Ebe ^= De;
        BCa = keccak_rol(Ebe, 1);
        Egi ^= Di;
        BCe = keccak_rol(Egi, 6);
        Eko ^= Do;
        BCi = keccak_rol(Eko, 25);
        Emu ^= Du;
        BCo = keccak_rol(Emu, 8);
        Esa ^= Da;
        BCu = keccak_rol(Esa, 18);
        Aka = BCa ^ ((!BCe) & BCi);
        Ake = BCe ^ ((!BCi) & BCo);
        Aki = BCi ^ ((!BCo) & BCu);
        Ako = BCo ^ ((!BCu) & BCa);
        Aku = BCu ^ ((!BCa) & BCe);

        Ebu ^= Du;
        BCa = keccak_rol(Ebu, 27);
        Ega ^= Da;
        BCe = keccak_rol(Ega, 36);
        Eke ^= De;
        BCi = keccak_rol(Eke, 10);
        Emi ^= Di;
        BCo = keccak_rol(Emi, 15);
        Eso ^= Do;
        BCu = keccak_rol(Eso, 56);
        Ama = BCa ^ ((!BCe) & BCi);
        Ame = BCe ^ ((!BCi) & BCo);
        Ami = BCi ^ ((!BCo) & BCu);
        Amo = BCo ^ ((!BCu) & BCa);
        Amu = BCu ^ ((!BCa) & BCe);

        Ebi ^= Di;
        BCa = keccak_rol(Ebi, 62);
        Ego ^= Do;
        BCe = keccak_rol(Ego, 55);
        Eku ^= Du;
        BCi = keccak_rol(Eku, 39);
        Ema ^= Da;
        BCo = keccak_rol(Ema, 41);
        Ese ^= De;
        BCu = keccak_rol(Ese, 2);
        Asa = BCa ^ ((!BCe) & BCi);
        Ase = BCe ^ ((!BCi) & BCo);
        Asi = BCi ^ ((!BCo) & BCu);
        Aso = BCo ^ ((!BCu) & BCa);
        Asu = BCu ^ ((!BCa) & BCe);

        round += 2;
    }

    /* copyToState(state, A) */
    state[0] = Aba;
    state[1] = Abe;
    state[2] = Abi;
    state[3] = Abo;
    state[4] = Abu;
    state[5] = Aga;
    state[6] = Age;
    state[7] = Agi;
    state[8] = Ago;
    state[9] = Agu;
    state[10] = Aka;
    state[11] = Ake;
    state[12] = Aki;
    state[13] = Ako;
    state[14] = Aku;
    state[15] = Ama;
    state[16] = Ame;
    state[17] = Ami;
    state[18] = Amo;
    state[19] = Amu;
    state[20] = Asa;
    state[21] = Ase;
    state[22] = Asi;
    state[23] = Aso;
    state[24] = Asu;
}

/// Keccak-f\[1600\], in place.
pub(crate) fn keccakf1600_permute(state: &mut [u64; KECCAK_LANES]) {
    if keccak_f1600_x1_native(state) == NativeResult::Success {
        return;
    }

    keccakf1600_permute_c(state);
}
