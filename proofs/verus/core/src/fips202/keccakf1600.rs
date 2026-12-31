// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Keccak-f[1600] and access to its state; mirrors
//! `mlkem/src/fips202/keccakf1600.c`.

/* Based on the CC0 implementation from @[mupq] and the public domain
 * implementation @[supercop, crypto_hash/keccakc512/simple/]
 * by Ronny Van Keer, and the public domain @[tweetfips] implementation. */

use super::native::*;
#[cfg(verus_only)]
use crate::lemmas::sponge::*;
#[cfg(verus_only)]
use crate::{
    lemmas::{keccak::*, keccak_bytes::*},
    specs::fips202::keccak::*,
};
#[cfg(verus_only)]
use vstd::prelude::*;

#[verus_verify]
pub(crate) const KECCAK_LANES: usize = 25;
#[verus_verify]
pub(crate) const KECCAK_WAY: usize = 4;

#[verus_verify]
const KECCAK_NROUNDS: usize = 24;

#[inline(always)]
#[verus_spec(result =>
    requires
        0 < offset < 64,
    ensures
        result == keccak_rotate_left(a, offset as i32),
)]
fn keccak_rol(a: u64, offset: u32) -> u64 {
    proof! {
        rotate_left_eq(a, offset);
    }
    a.rotate_left(offset)
}

/* C treats the state as an array of bytes on little-endian targets, and has
 * the last loop of each function for others. Safe Rust has no such view, so
 * handle whole lanes first, which works for both. */

/// Copies `data.len()` bytes from the state, from byte `offset` on.
#[verus_spec(
    requires
        offset + old(data)@.len() <= 200,
    ensures
        final(data)@ == keccak_extract_bytes(
            old(data)@, state@, offset as nat, old(data)@.len(),
        ),
)]
pub(crate) fn keccakf1600_extract_bytes(
    state: &[u64; KECCAK_LANES],
    data: &mut [u8],
    offset: usize,
) {
    let mut start = 0;
    if offset == 0 {
        let mut lane = 0;
        proof! {
            keccak_extract_bytes_init(data@, state@, 0);
        }
        #[verus_spec(
            invariant
                start == 8 * lane,
                start <= data@.len() == old(data)@.len(),
                data@ == keccak_extract_bytes(old(data)@, state@, 0, start as nat),
            decreases KECCAK_LANES - lane,
        )]
        while lane < KECCAK_LANES && data.len() - start >= 8 {
            proof_decl! {
                let ghost before = data@;
            }
            data[start..start + 8].copy_from_slice(&state[lane].to_le_bytes());
            proof! {
                extract_lane_step(before, data@, old(data)@, state@, lane as nat);
            }
            start += 8;
            lane += 1;
        }
    }

    proof! {
        if start == 0 {
            keccak_extract_bytes_init(data@, state@, offset as nat);
        }
    }
    #[verus_spec(iter =>
        invariant
            offset + old(data)@.len() <= 200,
            iter.iter.end == old(data)@.len(),
            data@.len() == old(data)@.len(),
            data@ == keccak_extract_bytes(old(data)@, state@, offset as nat, i as nat),
    )]
    for i in start..data.len() {
        proof_decl! {
            let ghost before = data@;
        }
        proof! {
            byte_position((offset + i) as usize);
            state_byte_eq(state@, (offset + i) as usize);
        }
        data[i] = ((state[(offset + i) >> 3] >> (8 * ((offset + i) & 0x07))) & 0xFF) as u8;
        proof! {
            keccak_extract_bytes_step(
                before, data@, old(data)@, state@, offset as nat, i as nat,
            );
        }
    }
}

/// XORs `data.len()` bytes into the state, from byte `offset` on.
#[verus_spec(
    requires
        offset + data@.len() <= 200,
    ensures
        final(state)@ == keccak_xor_bytes(old(state)@, data@, offset as nat, data@.len()),
)]
pub(crate) fn keccakf1600_xor_bytes(state: &mut [u64; KECCAK_LANES], data: &[u8], offset: usize) {
    let mut start = 0;
    if offset == 0 {
        let mut rest = data;
        let mut lane = 0;
        #[verus_spec(
            invariant
                8 * lane <= data@.len(),
                rest@ =~= data@.subrange(8 * lane, data@.len() as int),
                state@ == keccak_xor_bytes(old(state)@, data@, 0, 8 * lane as nat),
            decreases KECCAK_LANES - lane,
        )]
        while lane < KECCAK_LANES && rest.len() >= 8 {
            proof! {
                xor_lane_step(old(state)@, data@, lane as nat);
                assert(rest@.subrange(0, 8)
                    =~= data@.subrange(8 * lane as int, 8 * lane as int + 8));
            }
            state[lane] ^= u64::from_le_bytes(*rest.first_chunk().unwrap());
            rest = &rest[8..];
            lane += 1;
        }
        start = 8 * lane;
    }

    #[verus_spec(
        invariant
            offset + data@.len() <= 200,
            state@ == keccak_xor_bytes(old(state)@, data@, offset as nat, i as nat),
    )]
    for i in start..data.len() {
        proof! {
            byte_position((offset + i) as usize);
            xor_byte_eq(state@, (offset + i) as usize, data@[i as int]);
        }
        state[(offset + i) >> 3] ^= u64::from(data[i]) << (8 * ((offset + i) & 0x07));
    }
}

#[verus_spec(
    requires
        offset + old(data0)@.len() <= 200,
        old(data0)@.len() == old(data1)@.len() == old(data2)@.len() == old(data3)@.len(),
    ensures
        final(data0)@ == keccak_extract_bytes(
            old(data0)@, state@[0]@, offset as nat, old(data0)@.len(),
        ),
        final(data1)@ == keccak_extract_bytes(
            old(data1)@, state@[1]@, offset as nat, old(data1)@.len(),
        ),
        final(data2)@ == keccak_extract_bytes(
            old(data2)@, state@[2]@, offset as nat, old(data2)@.len(),
        ),
        final(data3)@ == keccak_extract_bytes(
            old(data3)@, state@[3]@, offset as nat, old(data3)@.len(),
        ),
)]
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
#[verus_spec(
    requires
        offset + old(data0)@.len() <= 200,
        old(data0)@.len() == old(data1)@.len() == old(data2)@.len() == old(data3)@.len(),
    ensures
        final(data0)@ == keccak_extract_bytes(
            old(data0)@, old(state)@[0]@, offset as nat, old(data0)@.len(),
        ),
        final(data1)@ == keccak_extract_bytes(
            old(data1)@, old(state)@[1]@, offset as nat, old(data1)@.len(),
        ),
        final(data2)@ == keccak_extract_bytes(
            old(data2)@, old(state)@[2]@, offset as nat, old(data2)@.len(),
        ),
        final(data3)@ == keccak_extract_bytes(
            old(data3)@, old(state)@[3]@, offset as nat, old(data3)@.len(),
        ),
        final(state)@ == old(state)@,
)]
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

#[verus_spec(
    requires
        offset + data0@.len() <= 200,
        data0@.len() == data1@.len() == data2@.len() == data3@.len(),
    ensures
        final(state)@[0]@
            == keccak_xor_bytes(old(state)@[0]@, data0@, offset as nat, data0@.len()),
        final(state)@[1]@
            == keccak_xor_bytes(old(state)@[1]@, data1@, offset as nat, data1@.len()),
        final(state)@[2]@
            == keccak_xor_bytes(old(state)@[2]@, data2@, offset as nat, data2@.len()),
        final(state)@[3]@
            == keccak_xor_bytes(old(state)@[3]@, data3@, offset as nat, data3@.len()),
)]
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
#[verus_spec(
    requires
        offset + data0@.len() <= 200,
        data0@.len() == data1@.len() == data2@.len() == data3@.len(),
    ensures
        final(state)@[0]@
            == keccak_xor_bytes(old(state)@[0]@, data0@, offset as nat, data0@.len()),
        final(state)@[1]@
            == keccak_xor_bytes(old(state)@[1]@, data1@, offset as nat, data1@.len()),
        final(state)@[2]@
            == keccak_xor_bytes(old(state)@[2]@, data2@, offset as nat, data2@.len()),
        final(state)@[3]@
            == keccak_xor_bytes(old(state)@[3]@, data3@, offset as nat, data3@.len()),
)]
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
#[verus_spec(
    ensures
        final(state)@[0]@ == keccak_f1600(old(state)@[0]@),
        final(state)@[1]@ == keccak_f1600(old(state)@[1]@),
        final(state)@[2]@ == keccak_f1600(old(state)@[2]@),
        final(state)@[3]@ == keccak_f1600(old(state)@[3]@),
)]
pub(crate) fn keccakf1600x4_permute(state: &mut [[u64; KECCAK_LANES]; KECCAK_WAY]) {
    proof! {
        broadcast use hol_light_keccak_eq;
    }
    if keccak_f1600_x4_native(state) == NativeResult::Success {
        return;
    }

    keccakf1600_permute(&mut state[0]);
    keccakf1600_permute(&mut state[1]);
    keccakf1600_permute(&mut state[2]);
    keccakf1600_permute(&mut state[3]);
}

#[verus_spec(ensures KECCAKF_ROUND_CONSTANTS@ == keccak_round_constants())]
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
#[verus_spec(
    ensures
        final(state)@ == keccak_f1600(old(state)@),
)]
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
    proof! {
        assert(seq![
            Aba, Abe, Abi, Abo, Abu,
            Aga, Age, Agi, Ago, Agu,
            Aka, Ake, Aki, Ako, Aku,
            Ama, Ame, Ami, Amo, Amu,
            Asa, Ase, Asi, Aso, Asu,
        ] =~= keccak_rounds(state@, 0));
    }
    #[verus_spec(
        invariant
            round <= 24,
            round % 2 == 0,
            seq![
                Aba, Abe, Abi, Abo, Abu,
                Aga, Age, Agi, Ago, Agu,
                Aka, Ake, Aki, Ako, Aku,
                Ama, Ame, Ami, Amo, Amu,
                Asa, Ase, Asi, Aso, Asu,
            ] == keccak_rounds(old(state)@, round as nat),
            state@ == old(state)@,
        decreases 24 - round,
    )]
    while round < KECCAK_NROUNDS {
        proof_decl! {
            let ghost before = seq![
                Aba, Abe, Abi, Abo, Abu,
                Aga, Age, Agi, Ago, Agu,
                Aka, Ake, Aki, Ako, Aku,
                Ama, Ame, Ami, Amo, Amu,
                Asa, Ase, Asi, Aso, Asu,
            ];
        }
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
        proof_decl! {
            let ghost middle = seq![
                Eba, Ebe, Ebi, Ebo, Ebu,
                Ega, Ege, Egi, Ego, Egu,
                Eka, Eke, Eki, Eko, Eku,
                Ema, Eme, Emi, Emo, Emu,
                Esa, Ese, Esi, Eso, Esu,
            ];
        }
        proof! {
            assert(middle =~= keccak_round(before, keccak_round_constants()[round as int]));
            keccak_rounds_step(old(state)@, round as nat);
        }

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
        proof! {
            assert(seq![
                Aba, Abe, Abi, Abo, Abu,
                Aga, Age, Agi, Ago, Agu,
                Aka, Ake, Aki, Ako, Aku,
                Ama, Ame, Ami, Amo, Amu,
                Asa, Ase, Asi, Aso, Asu,
            ] =~= keccak_round(middle, keccak_round_constants()[round + 1]));
            keccak_rounds_step(old(state)@, (round + 1) as nat);
        }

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
    proof! {
        assert(state@ =~= keccak_f1600(old(state)@));
    }
}

/// Keccak-f\[1600\], in place.
#[verus_spec(
    ensures
        final(state)@ == keccak_f1600(old(state)@),
)]
pub(crate) fn keccakf1600_permute(state: &mut [u64; KECCAK_LANES]) {
    proof! {
        broadcast use hol_light_keccak_eq;
    }
    if keccak_f1600_x1_native(state) == NativeResult::Success {
        return;
    }

    keccakf1600_permute_c(state);
}
