// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Generation of the matrix A: the seeds and positions of its entries, and the
// permutation from bitreversed to the custom order of the backend.

use crate::assumptions::hol_light::avx_unorder;
use crate::lemmas::ntt_order::*;
use crate::lemmas::polynomial::*;
use crate::specs::algebra::*;
use crate::specs::fips203::ntt::*;
use crate::specs::fips203::pke::*;
use crate::specs::fips203::sampling::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::prelude::*;

verus! {

/// If `z` is `x`, permuted if the backend has a custom order, then `z` in NTT
/// domain represents the same polynomial as `x` in bitreversed order.
pub(crate) proof fn permute_to_custom_refines(custom_order: bool, x: Seq<i16>, z: Seq<i16>)
    requires
        x.len() == 256,
        custom_order ==> forall|i: nat| i < 256 ==>
            #[trigger] z[i as int] == x[avx_unorder(i) as int],
        !custom_order ==> z == x,
    ensures
        polynomial_from_ntt_order(custom_order, z) == polynomial_from_i16(x),
{
    reveal(polynomial_from_ntt_order);
    assert forall|i: int| 0 <= i < 256 implies
        z[#[trigger] ntt_slot(custom_order, i)] == x[i] by {
        avx_orders(i as nat);
    }
    assert(polynomial_from_ntt_order(custom_order, z).coefficients
        =~= polynomial_from_i16(x).coefficients);
}

/// `s` starts with the input of the XOF for entry `n` of the matrix, counted
/// row by row.
pub(crate) open spec fn matrix_xof_input<const K: usize>(
    s: Seq<u8>,
    seed: Seq<u8>,
    transposed: bool,
    n: int,
) -> bool {
    let row = (n / K as int) as u8;
    let column = (n % K as int) as u8;
    &&& s.subrange(0, 32) == seed
    &&& s[32] == if transposed { row } else { column }
    &&& s[33] == if transposed { column } else { row }
}

/// What the code computes: the matrix of FIPS 203, or its transpose
pub(crate) open spec fn generate_matrix<const K: usize>(
    seed: Seq<u8>,
    transposed: bool,
) -> NttMatrix<K> {
    if transposed { transpose(sample_matrix(seed)) } else { sample_matrix(seed) }
}

/// Entry `n` of the matrix, counted row by row
pub(crate) open spec fn generated_entry<const K: usize>(
    seed: Seq<u8>,
    transposed: bool,
    n: int,
) -> Polynomial {
    generate_matrix::<K>(seed, transposed).rows[n / K as int].polynomials[n % K as int]
}

pub(crate) proof fn generated_entry_definition<const K: usize>(
    s: Seq<u8>,
    seed: Seq<u8>,
    transposed: bool,
    n: int,
)
    requires
        34 <= s.len(),
        seed.len() == 32,
        sampling_terminates::<K>(seed),
        0 < K <= 255,
        0 <= n < K * K,
        matrix_xof_input::<K>(s, seed, transposed, n),
    ensures
        SampleNTT_terminates(s.subrange(0, 34)),
        generated_entry::<K>(seed, transposed, n) == SampleNTT(s.subrange(0, 34)),
{
    assert(0 <= n / K as int && n / (K as int) < K) by (nonlinear_arith)
        requires
            0 < K,
            0 <= n < K * K,
    ;
    let (row, column) = (n / K as int, n % K as int);
    let (i, j) = if transposed { (column, row) } else { (row, column) };
    assert forall|k: int| 0 <= k < 32 implies s[k] == seed[k] by {
        assert(s.subrange(0, 32)[k] == s[k]);
    }
    assert(s.subrange(0, 34) =~= entry_seed(seed, i, j));
}

pub(crate) proof fn generate_matrix_valid<const K: usize>(seed: Seq<u8>, transposed: bool)
    requires
        sampling_terminates::<K>(seed),
    ensures
        generate_matrix::<K>(seed, transposed).valid(),
{
    assert forall|i: int, j: int| 0 <= i < K && 0 <= j < K implies
        SampleNTT(#[trigger] entry_seed(seed, i, j)).valid() by {
        reveal(SampleNTT_terminates);
        reveal(SampleNTT);
    }
    let A = sample_matrix::<K>(seed);
    assert forall|i: int, j: int| 0 <= i < K && 0 <= j < K implies
        (#[trigger] A.rows[i].polynomials[j]).valid() by {
        assert(SampleNTT(entry_seed(seed, i, j)).valid());
    }
}

/// The entry in a row and column has this number.
pub(crate) proof fn matrix_position(k: int, row: int, column: int)
    requires
        0 <= row < k,
        0 <= column < k,
    ensures
        0 <= row * k + column < k * k,
        (row * k + column) / k == row,
        (row * k + column) % k == column,
{
    assert(row * k + column < k * k) by (nonlinear_arith)
        requires
            row + 1 <= k,
            0 <= column < k,
    ;
    assert(0 <= row * k) by (nonlinear_arith)
        requires
            0 <= row,
            0 <= k,
    ;
    lemma_fundamental_div_mod_converse(row * k + column, k, row, column);
}

} // verus!
