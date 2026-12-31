// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Lemmas for the annotations of poly.rs: steps of the scalar reductions, of the
// butterfly loops, and what the assumptions about the backend mean for a
// polynomial.

use crate::assumptions::{backend, hol_light::*};
use crate::lemmas::algebra::*;
use crate::lemmas::bounds::*;
use crate::lemmas::hol_light_ntt::*;
use crate::lemmas::montgomery::*;
use crate::lemmas::ntt::*;
use crate::lemmas::ntt_order::*;
use crate::lemmas::polynomial::*;
use crate::lemmas::words::*;
use crate::specs::algebra::*;
use crate::specs::fips203::ntt::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::prelude::*;

verus! {

// =============================================================================
// Scalar reductions
// =============================================================================

/// The low half of `a - t * q` vanishes in `montgomery_reduce`.
pub(crate) proof fn montgomery_numerator(
    a: i32,
    a_reduced: u16,
    a_inverted: u16,
    t: i16,
    numerator: i32,
)
    requires
        a_reduced == a as u16,
        a_inverted == (a_reduced as u32).wrapping_mul(62209) as u16,
        t == a_inverted as i16,
        numerator == a - t * 3329,
    ensures
        numerator & 65535i32 == 0,
{
    assert(a.wrapping_sub((t as i32).wrapping_mul(3329i32)) & 65535i32 == 0)
        by (bit_vector)
        requires
            a_reduced == a as u16,
            a_inverted == (a_reduced as u32).wrapping_mul(62209) as u16,
            t == a_inverted as i16;
    assert(-32768 * 3329 <= t * 3329 <= 32767 * 3329);
    assert(numerator == a.wrapping_sub((t as i32).wrapping_mul(3329i32)));
}

/// `t` in `barrett_reduce` is close enough to `a / q`.
pub(crate) proof fn barrett_quotient(a: i16, t: i32)
    requires
        t == (20159i32.wrapping_mul(a as i32).wrapping_add(33554432i32)) >> 26,
    ensures
        -10 <= t <= 10,
        -1665 < a - t * 3329 < 1665,
        zq(a - t * 3329) == zq(a as int),
{
    barrett_quotient_bounds(a as i32, t);
    assert(a - t * 3329 == 3329 * (-t) + a) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
        -t as int,
        a as int,
        3329,
    );
}

// =============================================================================
// Coefficient-wise functions
// =============================================================================

pub(crate) proof fn same_residues(x: Seq<i16>, z: Seq<i16>)
    requires
        x.len() == 256,
        z.len() == 256,
        forall|i: int| 0 <= i < 256 ==> zq(#[trigger] z[i] as int) == zq(x[i] as int),
    ensures
        polynomial_from_i16(z) == polynomial_from_i16(x),
{
    assert(polynomial_from_i16(z).coefficients
        =~= polynomial_from_i16(x).coefficients);
}

pub(crate) proof fn tomont_refines(x: Seq<i16>, z: Seq<i16>)
    requires
        x.len() == 256,
        z.len() == 256,
        forall|i: int| 0 <= i < 256 ==> zq(#[trigger] z[i] as int)
            == zq_mul(zq(x[i] as int), zq(montgomery_radix())),
    ensures
        polynomial_from_i16(z)
            == polynomial_to_montgomery(polynomial_from_i16(x)),
{
    let p = polynomial_from_i16(x);
    assert forall|i: int| 0 <= i < 256 implies
        #[trigger] polynomial_from_i16(z).coefficients[i]
            == polynomial_to_montgomery(p).coefficients[i] by {
        assert(zq(z[i] as int)
            == zq_mul(zq(x[i] as int), zq(montgomery_radix())));
    }
    assert(polynomial_from_i16(z).coefficients
        =~= polynomial_to_montgomery(p).coefficients);
}

pub(crate) proof fn reduce_native_refines(x: Seq<i16>, z: Seq<i16>)
    requires
        x.len() == 256,
        z.len() == 256,
        backend::available(),
        reduce_post(x, z),
    ensures
        polynomial_from_i16(z) == polynomial_from_i16(x),
        forall|i: int| 0 <= i < 256 ==> 0 <= #[trigger] z[i] < 3329,
{
    assert forall|i: int| 0 <= i < 256 implies {
        &&& zq(#[trigger] z[i] as int) == zq(x[i] as int)
        &&& 0 <= z[i] < 3329
    } by {
        assert(z[i as nat as int] as int == ival(x)(i as nat) % 3329);
    }
    same_residues(x, z);
}

pub(crate) proof fn tomont_native_refines(x: Seq<i16>, z: Seq<i16>)
    requires
        x.len() == 256,
        z.len() == 256,
        backend::available(),
        tomont_post(x, z),
    ensures
        polynomial_from_i16(z)
            == polynomial_to_montgomery(polynomial_from_i16(x)),
        seq_abs_bound(z, 0, 256, 3329),
{
    assert forall|i: int| 0 <= i < 256 implies {
        &&& zq(#[trigger] z[i] as int)
            == zq_mul(zq(x[i] as int), zq(montgomery_radix()))
        &&& -3329 < z[i] < 3329
    } by {
        assert(vstd::arithmetic::power::pow(2, 16) == 65536) by {
            reveal_with_fuel(vstd::arithmetic::power::pow, 17);
        }
        assert(congruent(
            z[i as nat as int] as int,
            tomont_3329(ival(x))(i as nat),
        ));
        vstd::arithmetic::div_mod::lemma_mod_equivalence(
            z[i] as int,
            (65536 * x[i]) % 3329,
            3329,
        );
        zq_mul_refines(65536, x[i] as int);
        zq_mul_commutes(zq(65536), zq(x[i] as int));
    }
    tomont_refines(x, z);
}

// =============================================================================
// Butterflies
// =============================================================================

/// `(new_a, new_b)` is a forward butterfly of `(a, b)`.
pub(crate) open spec fn ntt_butterfly(
    a: i16,
    b: i16,
    twiddle: Zq,
    bound: int,
    new_a: i16,
    new_b: i16,
) -> bool {
    &&& zq(new_a as int) == zq_add(zq(a as int), zq_mul(twiddle, zq(b as int)))
    &&& zq(new_b as int) == zq_sub(zq(a as int), zq_mul(twiddle, zq(b as int)))
    &&& -(bound + 3329) < new_a < bound + 3329
    &&& -(bound + 3329) < new_b < bound + 3329
}

pub(crate) proof fn ntt_butterfly_intro(
    a: i16,
    b: i16,
    t: i16,
    twiddle: Zq,
    bound: int,
    new_a: i16,
    new_b: i16,
)
    requires
        zq(t as int) == zq_mul(zq(b as int), twiddle),
        -3329 < t < 3329,
        -bound < a < bound,
        new_a == a + t,
        new_b == a - t,
    ensures
        ntt_butterfly(a, b, twiddle, bound, new_a, new_b),
{
    zq_mul_commutes(zq(b as int), twiddle);
    zq_add_refines(a as int, t as int);
    zq_sub_refines(a as int, t as int);
}

/// The array after some of the blocks of a layer: `done` coefficients are those
/// of `result`, and the others are unchanged.
pub(crate) open spec fn layer_progress(
    current: Seq<i16>,
    initial: Seq<i16>,
    result: Seq<Zq>,
    done: int,
) -> bool {
    &&& current.len() == 256
    &&& forall|k: int| 0 <= k < 256 ==> zq(#[trigger] current[k] as int) == if k < done {
        result[k]
    } else {
        zq(initial[k] as int)
    }
}

pub(crate) proof fn forward_layer_step(
    before: Seq<i16>,
    after: Seq<i16>,
    initial: Seq<i16>,
    layer: nat,
    block: nat,
    bound: int,
)
    requires
        1 <= layer <= 7,
        initial.len() == 256,
        after.len() == 256,
        ({
            let start = block * (2 * ntt_layer_len(layer));
            let len = ntt_layer_len(layer);
            &&& start + 2 * len <= 256
            &&& layer_progress(
                before, initial, forward_layer(zq_seq(initial), layer), start as int,
            )
            &&& forall|k: int| 0 <= k < 256 && !(start <= k < start + 2 * len) ==>
                #[trigger] after[k] == before[k]
            &&& forall|k: int| start <= k < start + len ==> ntt_butterfly(
                before[k],
                before[k + len],
                ntt_twiddle(ntt_layer_block_count(layer) + block),
                bound,
                #[trigger] after[k],
                after[k + len],
            )
        }),
    ensures
        layer_progress(
            after,
            initial,
            forward_layer(zq_seq(initial), layer),
            (block * (2 * ntt_layer_len(layer)) + 2 * ntt_layer_len(layer)) as int,
        ),
{
    let len = ntt_layer_len(layer) as int;
    let start = block * (2 * len);
    let result = forward_layer(zq_seq(initial), layer);
    ntt_layer_geometry(layer);
    assert forall|k: int| start <= k < start + 2 * len implies
        zq(#[trigger] after[k] as int) == result[k] by {
        lemma_fundamental_div_mod_converse(k, 2 * len, block as int, k - start);
        let low = if k < start + len { k } else { k - len };
        assert(ntt_butterfly(
            before[low],
            before[low + len],
            ntt_twiddle(ntt_layer_block_count(layer) + block),
            bound,
            after[low],
            after[low + len],
        ));
        assert(zq(before[low] as int) == zq(initial[low] as int));
        assert(zq(before[low + len] as int) == zq(initial[low + len] as int));
    }
}

/// `(new_a, new_b)` is an inverse butterfly of `(a, b)`.
pub(crate) open spec fn invntt_butterfly(
    a: i16,
    b: i16,
    twiddle: Zq,
    new_a: i16,
    new_b: i16,
) -> bool {
    &&& zq(new_a as int) == zq_add(zq(a as int), zq(b as int))
    &&& zq(new_b as int) == zq_mul(twiddle, zq_sub(zq(b as int), zq(a as int)))
    &&& -3329 < new_a < 3329
    &&& -3329 < new_b < 3329
}

pub(crate) proof fn invntt_butterfly_intro(
    a: i16,
    b: i16,
    twiddle: Zq,
    new_a: i16,
    new_b: i16,
)
    requires
        zq(new_a as int) == zq(a + b),
        zq(new_b as int) == zq_mul(zq(b - a), twiddle),
        -3329 < new_a < 3329,
        -3329 < new_b < 3329,
    ensures
        invntt_butterfly(a, b, twiddle, new_a, new_b),
{
    zq_add_refines(a as int, b as int);
    zq_sub_refines(b as int, a as int);
    zq_mul_commutes(zq(b - a), twiddle);
}

pub(crate) proof fn inverse_layer_step(
    before: Seq<i16>,
    after: Seq<i16>,
    initial: Seq<i16>,
    layer: nat,
    block: nat,
)
    requires
        1 <= layer <= 7,
        initial.len() == 256,
        after.len() == 256,
        ({
            let start = block * (2 * ntt_layer_len(layer));
            let len = ntt_layer_len(layer);
            &&& start + 2 * len <= 256
            &&& layer_progress(
                before, initial, inverse_layer(zq_seq(initial), layer), start as int,
            )
            &&& forall|k: int| 0 <= k < 256 && !(start <= k < start + 2 * len) ==>
                #[trigger] after[k] == before[k]
            &&& forall|k: int| start <= k < start + len ==> invntt_butterfly(
                before[k],
                before[k + len],
                ntt_twiddle((pow2(layer) - 1 - block) as nat),
                #[trigger] after[k],
                after[k + len],
            )
        }),
    ensures
        layer_progress(
            after,
            initial,
            inverse_layer(zq_seq(initial), layer),
            (block * (2 * ntt_layer_len(layer)) + 2 * ntt_layer_len(layer)) as int,
        ),
{
    let len = ntt_layer_len(layer) as int;
    let start = block * (2 * len);
    let result = inverse_layer(zq_seq(initial), layer);
    ntt_layer_geometry(layer);
    assert forall|k: int| start <= k < start + 2 * len implies
        zq(#[trigger] after[k] as int) == result[k] by {
        lemma_fundamental_div_mod_converse(k, 2 * len, block as int, k - start);
        let low = if k < start + len { k } else { k - len };
        assert(invntt_butterfly(
            before[low],
            before[low + len],
            ntt_twiddle((pow2(layer) - 1 - block) as nat),
            after[low],
            after[low + len],
        ));
        assert(zq(before[low] as int) == zq(initial[low] as int));
        assert(zq(before[low + len] as int) == zq(initial[low + len] as int));
    }
}

/// The shifts in the code
pub(crate) proof fn ntt_layer_shifts(layer: u32)
    requires
        1 <= layer <= 7,
    ensures
        1usize << ((layer - 1) as u32) == ntt_layer_block_count(layer as nat),
        256usize >> layer == ntt_layer_len(layer as nat),
        1usize << layer == pow2(layer as nat),
{
    ntt_layer_geometry(layer as nat);
    assert(1usize << 0u32 == 1 && 1usize << 1u32 == 2 && 1usize << 2u32 == 4 && 1usize << 3u32 == 8
        && 1usize << 4u32 == 16 && 1usize << 5u32 == 32 && 1usize << 6u32 == 64
        && 1usize << 7u32 == 128) by (bit_vector);
    assert(256usize >> 1u32 == 128 && 256usize >> 2u32 == 64 && 256usize >> 3u32 == 32
        && 256usize >> 4u32 == 16 && 256usize >> 5u32 == 8 && 256usize >> 6u32 == 4
        && 256usize >> 7u32 == 2) by (bit_vector);
}

/// If a block does not start at the end of the array, it is one of the layer.
pub(crate) proof fn ntt_layer_block(layer: nat, block: nat)
    requires
        1 <= layer <= 7,
        block * (2 * ntt_layer_len(layer)) < 256,
    ensures
        block < ntt_layer_block_count(layer) <= 64,
        pow2(layer) == 2 * ntt_layer_block_count(layer),
        block * (2 * ntt_layer_len(layer)) + 2 * ntt_layer_len(layer) <= 256,
        (block + 1) * (2 * ntt_layer_len(layer))
            == block * (2 * ntt_layer_len(layer)) + 2 * ntt_layer_len(layer),
        0 < ntt_layer_len(layer),
{
    let len = ntt_layer_len(layer);
    let count = ntt_layer_block_count(layer);
    ntt_layer_geometry(layer);
    assert(block < count) by (nonlinear_arith)
        requires
            block * (2 * len) < 256,
            count * (2 * len) == 256,
    ;
    assert((block + 1) * (2 * len) == block * (2 * len) + 2 * len) by (nonlinear_arith);
    assert((block + 1) * (2 * len) <= 256) by (nonlinear_arith)
        requires
            block + 1 <= count,
            count * (2 * len) == 256,
    ;
}

// =============================================================================
// The transforms
// =============================================================================

pub(crate) proof fn storage_in_standard_order(values: Seq<i16>)
    requires
        values.len() == 256,
    ensures
        polynomial_from_ntt_order(false, values) == polynomial_from_i16(values),
{
    reveal(polynomial_from_ntt_order);
    assert(polynomial_from_ntt_order(false, values).coefficients
        =~= polynomial_from_i16(values).coefficients);
}

pub(crate) proof fn ntt_c_refines(x: Seq<i16>, z: Seq<i16>)
    requires
        x.len() == 256,
        z.len() == 256,
        zq_seq(z) == ntt_stage(zq_seq(x), 7),
    ensures
        polynomial_from_ntt_order(false, z) == NTT(polynomial_from_i16(x)),
{
    ntt_stage_end(polynomial_from_i16(x));
    storage_in_standard_order(z);
}

/// `scaled` is the input times F.
pub(crate) proof fn invntt_c_refines(x: Seq<i16>, scaled: Seq<i16>, z: Seq<i16>)
    requires
        x.len() == 256,
        z.len() == 256,
        forall|k: int| 0 <= k < 256 ==> #[trigger] zq_seq(scaled)[k]
            == zq_mul(zq(x[k] as int), montgomery_decode(1441)),
        zq_seq(z) == inverse_ntt_stage(zq_seq(scaled), 0),
    ensures
        polynomial_from_i16(z)
            == inverse_ntt_tomont(polynomial_from_ntt_order(false, x)),
{
    let p = polynomial_from_i16(x);
    storage_in_standard_order(x);
    assert(montgomery_decode(1441) == zq(512)) by (compute);
    assert forall|k: int| 0 <= k < 256 implies
        #[trigger] zq_seq(z)[k] == inverse_ntt_tomont(p).coefficients[k] by {
        let parity = (k % 2) as nat;
        let j = (k / 2) as nat;
        inverse_ntt_stage_end(zq_seq(scaled), k);
        inverse_ntt_sum_scale(p.coefficients, zq_seq(scaled), parity, 128, j, zq(512));
        inverse_ntt_tomont_coefficient(p, k);
    }
    assert(zq_seq(z) =~= inverse_ntt_tomont(p).coefficients);
}

pub(crate) proof fn ntt_native_refines(x: Seq<i16>, z: Seq<i16>)
    requires
        x.len() == 256,
        z.len() == 256,
        seq_abs_bound(x, 0, 256, 3329),
        backend::available(),
        backend::ntt_post(x, z),
    ensures
        polynomial_from_ntt_order(backend::custom_ntt_order(), z)
            == NTT(polynomial_from_i16(x)),
        seq_abs_bound(z, 0, 256, 8int * 3329),
{
    assert forall|i: int| 0 <= i < 256 implies
        -8 * 3329 < #[trigger] z[i] < 8 * 3329 by {
        assert(z[i as nat as int] == z[i]);
    }
    #[cfg(mlk_arith_backend_x86_64_default)]
    avx2_forward_ntt_refines(x, z);
    #[cfg(mlk_arith_backend_aarch64)]
    forward_ntt_refines(x, z);
}

pub(crate) proof fn invntt_native_refines(x: Seq<i16>, z: Seq<i16>)
    requires
        x.len() == 256,
        z.len() == 256,
        backend::available(),
        backend::intt_post(x, z),
    ensures
        polynomial_from_i16(z) == inverse_ntt_tomont(
            polynomial_from_ntt_order(backend::custom_ntt_order(), x),
        ),
        seq_abs_bound(z, 0, 256, 8int * 3329),
{
    assert forall|i: int| 0 <= i < 256 implies
        -8 * 3329 < #[trigger] z[i] < 8 * 3329 by {
        assert(z[i as nat as int] == z[i]);
    }
    #[cfg(mlk_arith_backend_x86_64_default)]
    avx2_inverse_ntt_refines(x, z);
    #[cfg(mlk_arith_backend_aarch64)]
    inverse_ntt_refines(x, z);
}

} // verus!
