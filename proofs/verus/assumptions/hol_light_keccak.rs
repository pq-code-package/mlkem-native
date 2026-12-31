// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The definitions in which the HOL Light proofs state what the Keccak assembly
// computes: proofs/hol_light/common/keccak_spec.ml and keccak_constants.ml.
//
// Names and formulas are those of HOL Light, so that they can be compared side
// by side. Correspondence: `^^`, `&&` and `~~` are `^`, `&` and `!`, where `^^`
// associates to the right; `EL i l` is `l[i]`; lists are sequences.

use vstd::prelude::*;
use vstd::wrapping::u64_specs;

verus! {

/// From the word library of HOL Light
pub open spec fn word_rol(x: u64, n: u32) -> u64 {
    u64_specs::rotate_left(x, n)
}

pub open spec fn round_constants() -> Seq<u64> {
    seq![
        0x0000000000000001u64,
        0x0000000000008082u64,
        0x800000000000808au64,
        0x8000000080008000u64,
        0x000000000000808bu64,
        0x0000000080000001u64,
        0x8000000080008081u64,
        0x8000000000008009u64,
        0x000000000000008au64,
        0x0000000000000088u64,
        0x0000000080008009u64,
        0x000000008000000au64,
        0x000000008000808bu64,
        0x800000000000008bu64,
        0x8000000000008089u64,
        0x8000000000008003u64,
        0x8000000000008002u64,
        0x8000000000000080u64,
        0x000000000000800au64,
        0x800000008000000au64,
        0x8000000080008081u64,
        0x8000000000008080u64,
        0x0000000080000001u64,
        0x8000000080008008u64,
    ]
}

/// An individual round, with input and output lists in row-major order
#[allow(non_snake_case)]
pub open spec fn keccak_round(RCi: u64, Alist: Seq<u64>) -> Seq<u64> {
    let A00 = Alist[0];
    let A10 = Alist[1];
    let A20 = Alist[2];
    let A30 = Alist[3];
    let A40 = Alist[4];
    let A01 = Alist[5];
    let A11 = Alist[6];
    let A21 = Alist[7];
    let A31 = Alist[8];
    let A41 = Alist[9];
    let A02 = Alist[10];
    let A12 = Alist[11];
    let A22 = Alist[12];
    let A32 = Alist[13];
    let A42 = Alist[14];
    let A03 = Alist[15];
    let A13 = Alist[16];
    let A23 = Alist[17];
    let A33 = Alist[18];
    let A43 = Alist[19];
    let A04 = Alist[20];
    let A14 = Alist[21];
    let A24 = Alist[22];
    let A34 = Alist[23];
    let A44 = Alist[24];
    let C0 = A00 ^ (A01 ^ (A02 ^ (A03 ^ A04)));
    let C1 = A10 ^ (A11 ^ (A12 ^ (A13 ^ A14)));
    let C2 = A20 ^ (A21 ^ (A22 ^ (A23 ^ A24)));
    let C3 = A30 ^ (A31 ^ (A32 ^ (A33 ^ A34)));
    let C4 = A40 ^ (A41 ^ (A42 ^ (A43 ^ A44)));
    let D0 = C4 ^ word_rol(C1, 1);
    let D1 = C0 ^ word_rol(C2, 1);
    let D2 = C1 ^ word_rol(C3, 1);
    let D3 = C2 ^ word_rol(C4, 1);
    let D4 = C3 ^ word_rol(C0, 1);
    let At00 = A00 ^ D0;
    let At01 = A01 ^ D0;
    let At02 = A02 ^ D0;
    let At03 = A03 ^ D0;
    let At04 = A04 ^ D0;
    let At10 = A10 ^ D1;
    let At11 = A11 ^ D1;
    let At12 = A12 ^ D1;
    let At13 = A13 ^ D1;
    let At14 = A14 ^ D1;
    let At20 = A20 ^ D2;
    let At21 = A21 ^ D2;
    let At22 = A22 ^ D2;
    let At23 = A23 ^ D2;
    let At24 = A24 ^ D2;
    let At30 = A30 ^ D3;
    let At31 = A31 ^ D3;
    let At32 = A32 ^ D3;
    let At33 = A33 ^ D3;
    let At34 = A34 ^ D3;
    let At40 = A40 ^ D4;
    let At41 = A41 ^ D4;
    let At42 = A42 ^ D4;
    let At43 = A43 ^ D4;
    let At44 = A44 ^ D4;
    let B00 = word_rol(At00, 0);
    let B01 = word_rol(At30, 28);
    let B02 = word_rol(At10, 1);
    let B03 = word_rol(At40, 27);
    let B04 = word_rol(At20, 62);
    let B10 = word_rol(At11, 44);
    let B11 = word_rol(At41, 20);
    let B12 = word_rol(At21, 6);
    let B13 = word_rol(At01, 36);
    let B14 = word_rol(At31, 55);
    let B20 = word_rol(At22, 43);
    let B21 = word_rol(At02, 3);
    let B22 = word_rol(At32, 25);
    let B23 = word_rol(At12, 10);
    let B24 = word_rol(At42, 39);
    let B30 = word_rol(At33, 21);
    let B31 = word_rol(At13, 45);
    let B32 = word_rol(At43, 8);
    let B33 = word_rol(At23, 15);
    let B34 = word_rol(At03, 41);
    let B40 = word_rol(At44, 14);
    let B41 = word_rol(At24, 61);
    let B42 = word_rol(At04, 18);
    let B43 = word_rol(At34, 56);
    let B44 = word_rol(At14, 2);
    seq![
        (B00 ^ ((!B10) & B20)) ^ RCi,
        B10 ^ ((!B20) & B30),
        B20 ^ ((!B30) & B40),
        B30 ^ ((!B40) & B00),
        B40 ^ ((!B00) & B10),
        B01 ^ ((!B11) & B21),
        B11 ^ ((!B21) & B31),
        B21 ^ ((!B31) & B41),
        B31 ^ ((!B41) & B01),
        B41 ^ ((!B01) & B11),
        B02 ^ ((!B12) & B22),
        B12 ^ ((!B22) & B32),
        B22 ^ ((!B32) & B42),
        B32 ^ ((!B42) & B02),
        B42 ^ ((!B02) & B12),
        B03 ^ ((!B13) & B23),
        B13 ^ ((!B23) & B33),
        B23 ^ ((!B33) & B43),
        B33 ^ ((!B43) & B03),
        B43 ^ ((!B03) & B13),
        B04 ^ ((!B14) & B24),
        B14 ^ ((!B24) & B34),
        B24 ^ ((!B34) & B44),
        B34 ^ ((!B44) & B04),
        B44 ^ ((!B04) & B14),
    ]
}

/// `n` rounds starting from `l`
pub open spec fn keccak(n: nat, l: Seq<u64>) -> Seq<u64>
    decreases n,
{
    if n == 0 {
        l
    } else {
        keccak_round(round_constants()[n - 1], keccak((n - 1) as nat, l))
    }
}

} // verus!
