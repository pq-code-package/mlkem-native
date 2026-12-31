// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The layers of the NTT and of the inverse NTT, and the proof that all seven of
// them compute the sums in FIPS 203.
//
// For both transforms, the coefficients after every layer are sums of the same
// kind as in the result, over fewer terms. One layer combines two such sums
// into one with twice as many terms.

use crate::lemmas::algebra::*;
use crate::specs::algebra::*;
use crate::specs::fips203::ntt::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::compute::RangeAll;
use vstd::prelude::*;

verus! {

// =============================================================================
// Layers
// =============================================================================

/// The twiddle factor at `index` in the table of the code, without the factor
/// 2^16
pub(crate) open spec fn ntt_twiddle(index: nat) -> Zq {
    zq_pow(mlkem_ntt_root(), reverse_bits(index, 7))
}

/// The distance between the two inputs of a butterfly
pub(crate) open spec fn ntt_layer_len(layer: nat) -> nat {
    256nat / pow2(layer)
}

pub(crate) open spec fn ntt_layer_block_count(layer: nat) -> nat {
    pow2((layer - 1) as nat)
}

pub(crate) proof fn ntt_layer_geometry(layer: nat)
    requires
        1 <= layer <= 7,
    ensures
        ntt_layer_len(layer) == ntt_layer_len((layer - 1) as nat) / 2,
        ntt_layer_len((layer - 1) as nat) == 2 * ntt_layer_len(layer),
        pow2(layer) == 2 * ntt_layer_block_count(layer),
        ntt_layer_block_count(layer) * (2 * ntt_layer_len(layer)) == 256,
        layer == 1 ==> ntt_layer_len(layer) == 128 && ntt_layer_block_count(layer) == 1,
        layer == 2 ==> ntt_layer_len(layer) == 64 && ntt_layer_block_count(layer) == 2,
        layer == 3 ==> ntt_layer_len(layer) == 32 && ntt_layer_block_count(layer) == 4,
        layer == 4 ==> ntt_layer_len(layer) == 16 && ntt_layer_block_count(layer) == 8,
        layer == 5 ==> ntt_layer_len(layer) == 8 && ntt_layer_block_count(layer) == 16,
        layer == 6 ==> ntt_layer_len(layer) == 4 && ntt_layer_block_count(layer) == 32,
        layer == 7 ==> ntt_layer_len(layer) == 2 && ntt_layer_block_count(layer) == 64,
{
    assert(ntt_layer_len(0) == 256 && ntt_layer_len(1) == 128 && ntt_layer_len(2) == 64
        && ntt_layer_len(3) == 32 && ntt_layer_len(4) == 16 && ntt_layer_len(5) == 8
        && ntt_layer_len(6) == 4 && ntt_layer_len(7) == 2) by (compute_only);
    reveal_with_fuel(pow2, 8);
    let blocks = ntt_layer_block_count(layer);
    let len = ntt_layer_len(layer);
    assert(blocks * (2 * len) == 256) by (nonlinear_arith)
        requires
            blocks == 1 && len == 128 || blocks == 2 && len == 64 || blocks == 4 && len == 32
                || blocks == 8 && len == 16 || blocks == 16 && len == 8
                || blocks == 32 && len == 4 || blocks == 64 && len == 2,
    ;
}

/// One layer of the NTT: `k / (2 * len)` is the block of butterflies that `k`
/// belongs to.
pub(crate) open spec fn forward_layer(input: Seq<Zq>, layer: nat) -> Seq<Zq> {
    let len = ntt_layer_len(layer) as int;
    Seq::new(256, |k: int| {
        let twiddle = ntt_twiddle((ntt_layer_block_count(layer) + k / (2 * len)) as nat);
        if k % (2 * len) < len {
            zq_add(input[k], zq_mul(twiddle, input[k + len]))
        } else {
            zq_sub(input[k - len], zq_mul(twiddle, input[k]))
        }
    })
}

/// One layer of the inverse NTT
pub(crate) open spec fn inverse_layer(input: Seq<Zq>, layer: nat) -> Seq<Zq> {
    let len = ntt_layer_len(layer) as int;
    Seq::new(256, |k: int| {
        let twiddle = ntt_twiddle((pow2(layer) - 1 - k / (2 * len)) as nat);
        if k % (2 * len) < len {
            zq_add(input[k], input[k + len])
        } else {
            zq_mul(twiddle, zq_sub(input[k], input[k - len]))
        }
    })
}

/// The block and the position in it, for blocks of `2 * h` and of `h` elements
proof fn half_blocks(k: int, h: int)
    requires
        0 < h,
        0 <= k,
    ensures
        k == k / (2 * h) * (2 * h) + k % (2 * h),
        0 <= k % (2 * h) < 2 * h,
        k % (2 * h) < h ==> {
            &&& k / h == 2 * (k / (2 * h))
            &&& k % h == k % (2 * h)
            &&& (k + h) / (2 * h) == k / (2 * h)
            &&& (k + h) % (2 * h) == k % (2 * h) + h
            &&& (k + h) / h == 2 * (k / (2 * h)) + 1
            &&& (k + h) % h == k % (2 * h)
        },
        h <= k % (2 * h) ==> {
            &&& k / h == 2 * (k / (2 * h)) + 1
            &&& k % h == k % (2 * h) - h
            &&& (k - h) / (2 * h) == k / (2 * h)
            &&& (k - h) % (2 * h) == k % (2 * h) - h
            &&& (k - h) / h == 2 * (k / (2 * h))
            &&& (k - h) % h == k % (2 * h) - h
        },
{
    let b = k / (2 * h);
    let r = k % (2 * h);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(k, 2 * h);
    vstd::arithmetic::div_mod::lemma_mod_bound(k, 2 * h);
    assert(b * (2 * h) == 2 * b * h && (2 * b + 1) * h == 2 * b * h + h) by (nonlinear_arith);
    assert((2 * h) * b == b * (2 * h)) by (nonlinear_arith);
    if r < h {
        lemma_fundamental_div_mod_converse(k, h, 2 * b, r);
        lemma_fundamental_div_mod_converse(k + h, 2 * h, b, r + h);
        lemma_fundamental_div_mod_converse(k + h, h, 2 * b + 1, r);
    } else {
        lemma_fundamental_div_mod_converse(k, h, 2 * b + 1, r - h);
        lemma_fundamental_div_mod_converse(k - h, 2 * h, b, r - h);
        lemma_fundamental_div_mod_converse(k - h, h, 2 * b, r - h);
    }
}

// =============================================================================
// NTT
// =============================================================================

/// The sum of f[start + j * stride] * x^j for all j < `count`; `count` > 0
pub(crate) open spec fn strided_sum(f: Seq<Zq>, start: int, stride: int, count: nat, x: Zq) -> Zq
    decreases count,
{
    if count <= 1 {
        f[start]
    } else {
        let j = (count - 1) as nat;
        zq_add(
            strided_sum(f, start, stride, j, x),
            zq_mul(f[start + j * stride], zq_pow(x, j)),
        )
    }
}

/// The coefficients of `f` after `layers` layers of the NTT: those of the
/// remainders of `f` modulo X^len - ζ^BitRev8(2^layers + b), for all blocks b
#[verifier::opaque]
pub(crate) open spec fn ntt_stage(f: Seq<Zq>, layers: nat) -> Seq<Zq> {
    let len = ntt_layer_len(layers) as int;
    Seq::new(256, |k: int|
        strided_sum(
            f,
            k % len,
            len,
            pow2(layers),
            zq_pow(mlkem_ntt_root(), reverse_bits((pow2(layers) + k / len) as nat, 8)),
        ))
}

/// ((a + x * b) + p * y) + q * (y * x) = (a + p * y) + x * (b + q * y)
proof fn regroup(a: Zq, b: Zq, p: Zq, q: Zq, x: Zq, y: Zq)
    ensures
        zq_add(zq_add(zq_add(a, zq_mul(x, b)), zq_mul(p, y)), zq_mul(q, zq_mul(y, x)))
            == zq_add(zq_add(a, zq_mul(p, y)), zq_mul(x, zq_add(b, zq_mul(q, y)))),
{
    let xb = zq_mul(x, b);
    let py = zq_mul(p, y);
    let qy = zq_mul(q, y);
    zq_mul_associates(q, y, x);
    zq_mul_commutes(qy, x);
    zq_mul_commutes(x, zq_add(b, qy));
    zq_mul_distributes_add(b, qy, x);
    zq_mul_commutes(b, x);
    zq_add_associates(a, xb, py);
    zq_add_commutes(xb, py);
    zq_add_associates(a, py, xb);
    zq_add_associates(zq_add(a, py), xb, zq_mul(x, qy));
}

/// A sum is that of its even terms and `x` times that of its odd terms.
proof fn split_sum(f: Seq<Zq>, start: int, stride: int, count: nat, x: Zq)
    requires
        0 < count,
        x == zq(x.residue),
    ensures
        strided_sum(f, start, stride, 2 * count, x) == zq_add(
            strided_sum(f, start, 2 * stride, count, zq_pow(x, 2)),
            zq_mul(x, strided_sum(f, start + stride, 2 * stride, count, zq_pow(x, 2))),
        ),
    decreases count,
{
    let j = (count - 1) as nat;
    let y = zq_pow(x, 2 * j);
    let p = f[start + j * (2 * stride)];
    let q = f[start + stride + j * (2 * stride)];
    reveal_with_fuel(strided_sum, 3);
    zq_mul_one(x);
    zq_mul_commutes(zq(1), x);
    zq_pow_mul(x, 2, j);
    assert(zq_pow(x, 2 * j + 1) == zq_mul(y, x));
    assert((2 * j) * stride == j * (2 * stride)) by (nonlinear_arith);
    assert((2 * j + 1) * stride == stride + j * (2 * stride)) by (nonlinear_arith);
    if j == 0 {
        assert(j * (2 * stride) == 0) by (nonlinear_arith) requires j == 0;
        assert(zq_pow(x, 1) == x) by { reveal_with_fuel(zq_pow, 2); }
        zq_mul_commutes(q, x);
    } else {
        split_sum(f, start, stride, j, x);
        regroup(
            strided_sum(f, start, 2 * stride, j, zq_pow(x, 2)),
            strided_sum(f, start + stride, 2 * stride, j, zq_pow(x, 2)),
            p, q, x, y,
        );
    }
}

/// a - x * b = a + (-x) * b
proof fn subtract_product(a: Zq, x: Zq, b: Zq)
    ensures
        zq_sub(a, zq_mul(x, b)) == zq_add(a, zq_mul(zq_sub(zq(0), x), b)),
{
    zq_mul_distributes_sub(zq(0), x, b);
    zq_mul_refines(0, b.residue);
    let p = zq_mul(x, b);
    zq_sub_refines(0, p.residue);
    zq_add_refines(a.residue, 0 - p.residue);
}

/// x^2 = (-x)^2 for the powers of ζ
proof fn root_squares(e: nat)
    ensures
        zq_pow(zq_pow(mlkem_ntt_root(), e), 2) == zq_pow(mlkem_ntt_root(), 2 * e),
        zq_pow(zq_pow(mlkem_ntt_root(), 128 + e), 2) == zq_pow(mlkem_ntt_root(), 2 * e),
{
    zq_pow_mul(mlkem_ntt_root(), e, 2);
    zq_pow_mul(mlkem_ntt_root(), 128 + e, 2);
    root_pow_mod(2 * e);
    root_pow_mod(2 * (128 + e));
}

proof fn reverse_bits_shifted(value: nat, width: nat)
    requires
        value < pow2(width),
    ensures
        reverse_bits(value, width + 1) == 2 * reverse_bits(value, width),
    decreases width,
{
    if width == 0 {
        reveal_with_fuel(reverse_bits, 2);
    } else {
        let w = (width - 1) as nat;
        reverse_bits_shifted(value / 2, w);
        let bit = value % 2;
        assert(bit * pow2(width) == 2 * (bit * pow2(w))) by (nonlinear_arith)
            requires
                pow2(width) == 2 * pow2(w),
        ;
    }
}

/// The points of the blocks that a layer splits block `n - 2^layers` into
proof fn split_points(n: nat)
    requires
        n < 128,
    ensures
        reverse_bits(n, 8) == 2 * reverse_bits(n, 7),
        reverse_bits(2 * n, 8) == reverse_bits(n, 7),
        reverse_bits(2 * n + 1, 8) == 128 + reverse_bits(n, 7),
{
    reveal_with_fuel(pow2, 8);
    reverse_bits_shifted(n, 7);
    assert((2 * n) / 2 == n && (2 * n) % 2 == 0);
    assert((2 * n + 1) / 2 == n && (2 * n + 1) % 2 == 1);
}

pub(crate) proof fn ntt_stage_step(f: Seq<Zq>, layer: nat)
    requires
        1 <= layer <= 7,
    ensures
        forward_layer(ntt_stage(f, (layer - 1) as nat), layer) == ntt_stage(f, layer),
{
    hide(zq_add);
    hide(zq_sub);
    hide(zq_mul);
    hide(zq_pow);
    hide(reverse_bits);
    reveal(ntt_stage);
    let before = ntt_stage(f, (layer - 1) as nat);
    let len = ntt_layer_len(layer) as int;
    let blocks = ntt_layer_block_count(layer);
    ntt_layer_geometry(layer);
    assert forall|k: int| 0 <= k < 256 implies
        #[trigger] forward_layer(before, layer)[k] == ntt_stage(f, layer)[k] by {
        half_blocks(k, len);
        let n = (blocks + k / (2 * len)) as nat;
        assert(n < 2 * blocks);
        split_points(n);
        let e = reverse_bits(n, 7);
        root_squares(e);
        zq_pow_is_reduced(mlkem_ntt_root(), e);
        zq_pow_is_reduced(mlkem_ntt_root(), 128 + e);
        let r = k % len;
        if k % (2 * len) < len {
            assert(2 * n == pow2(layer) + k / len);
            split_sum(f, r, len, blocks, zq_pow(mlkem_ntt_root(), e));
        } else {
            assert(2 * n + 1 == pow2(layer) + k / len);
            split_sum(f, r, len, blocks, zq_pow(mlkem_ntt_root(), 128 + e));
            root_pow_half(e);
            subtract_product(before[k - len], ntt_twiddle(n), before[k]);
        }
    }
    assert(forward_layer(before, layer) =~= ntt_stage(f, layer));
}

pub(crate) proof fn ntt_stage_start(f: Seq<Zq>)
    requires
        f.len() == 256,
    ensures
        ntt_stage(f, 0) == f,
{
    reveal(ntt_stage);
    assert(ntt_layer_len(0) == 256 && pow2(0) == 1) by (compute_only);
    assert(ntt_stage(f, 0) =~= f);
}

proof fn ntt_sum_is_strided(f: Seq<Zq>, parity: nat, count: nat, x: Zq)
    ensures
        ntt_sum(f, parity, count, x) == strided_sum(f, parity as int, 2, count, x),
    decreases count,
{
    if count > 1 {
        ntt_sum_is_strided(f, parity, (count - 1) as nat, x);
    }
}

/// Seven layers are the NTT of FIPS 203.
pub(crate) proof fn ntt_stage_end(f: Polynomial)
    ensures
        ntt_stage(f.coefficients, 7) == NTT(f).coefficients,
{
    reveal(ntt_stage);
    let result = NTT(f).coefficients;
    ntt_layer_geometry(7);
    assert forall|k: int| 0 <= k < 256 implies
        #[trigger] ntt_stage(f.coefficients, 7)[k] == result[k] by {
        let i = (k / 2) as nat;
        reverse_bits_block(i);
        ntt_sum_is_strided(
            f.coefficients,
            (k % 2) as nat,
            128,
            zq_pow(mlkem_ntt_root(), 2 * reverse_bits(i, 7) + 1),
        );
    }
    assert(ntt_stage(f.coefficients, 7) =~= result);
}

proof fn reverse_bits_block(i: nat)
    requires
        i < 128,
    ensures
        reverse_bits(128 + i, 8) == 2 * reverse_bits(i, 7) + 1,
{
    let ok = |i: int| reverse_bits((128 + i) as nat, 8) == 2 * reverse_bits(i as nat, 7) + 1;
    assert((0..128int).all_spec(
        |i: int| reverse_bits((128 + i) as nat, 8) == 2 * reverse_bits(i as nat, 7) + 1,
    )) by (compute_only);
    vstd::compute::all_spec_ensures(0..128int, ok);
    assert(ok(i as int));
}

// =============================================================================
// Inverse NTT
// =============================================================================

/// The sum in `inverse_ntt_sum`, for first <= i < first + `count`
pub(crate) open spec fn inverse_sum(
    f_hat: Seq<Zq>,
    parity: nat,
    first: nat,
    count: nat,
    j: nat,
) -> Zq
    decreases count,
{
    if count == 0 {
        zq(0)
    } else {
        let i = (first + count - 1) as nat;
        zq_add(
            inverse_sum(f_hat, parity, first, (count - 1) as nat, j),
            zq_mul(f_hat[(2 * i + parity) as int], zq_pow(inverse_ntt_point(i), j)),
        )
    }
}

/// The coefficients when `layers` layers of the inverse NTT are left: block b
/// has the sums over the pairs of coefficients that were stored there at first.
#[verifier::opaque]
pub(crate) open spec fn inverse_ntt_stage(f_hat: Seq<Zq>, layers: nat) -> Seq<Zq> {
    let len = ntt_layer_len(layers) as int;
    Seq::new(256, |k: int|
        inverse_sum(
            f_hat,
            (k % 2) as nat,
            (k / len * (len / 2)) as nat,
            (len / 2) as nat,
            (k % len / 2) as nat,
        ))
}

proof fn inverse_sum_append(
    f_hat: Seq<Zq>,
    parity: nat,
    first: nat,
    n: nat,
    m: nat,
    j: nat,
)
    ensures
        inverse_sum(f_hat, parity, first, n + m, j) == zq_add(
            inverse_sum(f_hat, parity, first, n, j),
            inverse_sum(f_hat, parity, first + n, m, j),
        ),
    decreases m,
{
    let left = inverse_sum(f_hat, parity, first, n, j);
    if m == 0 {
        zq_add_refines(left.residue, 0);
    } else {
        let i = (first + n + m - 1) as nat;
        inverse_sum_append(f_hat, parity, first, n, (m - 1) as nat, j);
        assert((n + m - 1) as nat == n + (m - 1) as nat);
        zq_add_associates(
            left,
            inverse_sum(f_hat, parity, first + n, (m - 1) as nat, j),
            zq_mul(f_hat[(2 * i + parity) as int], zq_pow(inverse_ntt_point(i), j)),
        );
    }
}

/// If the points to the power of `h` are all `c`, then this is a common factor.
proof fn inverse_sum_shift(
    f_hat: Seq<Zq>,
    parity: nat,
    first: nat,
    count: nat,
    j: nat,
    h: nat,
    c: Zq,
)
    requires
        forall|i: nat| first <= i < first + count ==>
            zq_pow(#[trigger] inverse_ntt_point(i), h) == c,
    ensures
        inverse_sum(f_hat, parity, first, count, h + j)
            == zq_mul(c, inverse_sum(f_hat, parity, first, count, j)),
    decreases count,
{
    if count == 0 {
        zq_mul_refines(c.residue, 0);
    } else {
        let i = (first + count - 1) as nat;
        let x = f_hat[(2 * i + parity) as int];
        let y = zq_pow(inverse_ntt_point(i), j);
        let rest = inverse_sum(f_hat, parity, first, (count - 1) as nat, j);
        inverse_sum_shift(f_hat, parity, first, (count - 1) as nat, j, h, c);
        zq_pow_add(inverse_ntt_point(i), h, j);
        zq_mul_commutes(c, y);
        zq_mul_associates(x, y, c);
        zq_mul_distributes_add(rest, zq_mul(x, y), c);
        zq_mul_commutes(c, zq_add(rest, zq_mul(x, y)));
        zq_mul_commutes(c, rest);
    }
}

/// With h = 2^(7 - layer), the exponent of ζ in `inverse_ntt_point(i)` to the
/// power of h is that of the twiddle factor for the block that i belongs to,
/// up to the sign.
spec fn inverse_exponent_ok(layer: nat, i: nat) -> bool {
    let h = ntt_layer_len(layer) / 2;
    let e = (256nat - (2 * reverse_bits(i, 7) + 1)) as nat;
    let twiddle = reverse_bits((pow2(layer) - 1 - i / (2 * h)) as nat, 7);
    (e * h) % 256 == (if i % (2 * h) < h { twiddle + 128 } else { twiddle }) % 256
}

proof fn inverse_point_power(layer: nat, i: nat)
    requires
        1 <= layer <= 7,
        i < 128,
    ensures
        ({
            let h = ntt_layer_len(layer) / 2;
            let twiddle = ntt_twiddle((pow2(layer) - 1 - i / (2 * h)) as nat);
            zq_pow(inverse_ntt_point(i), h) == if i % (2 * h) < h {
                zq_sub(zq(0), twiddle)
            } else {
                twiddle
            }
        }),
{
    hide(inverse_exponent_ok);
    let row = |l: int| (0..128int).all_spec(|i: int| inverse_exponent_ok(l as nat, i as nat));
    assert((1..8int).all_spec(
        |l: int| (0..128int).all_spec(|i: int| inverse_exponent_ok(l as nat, i as nat)),
    )) by (compute_only);
    vstd::compute::all_spec_ensures(1..8int, row);
    assert(row(layer as int));
    let cell = |i: int| inverse_exponent_ok(layer, i as nat);
    vstd::compute::all_spec_ensures(0..128int, cell);
    assert(cell(i as int));
    inverse_exponent_power(layer, i);
}

proof fn inverse_exponent_power(layer: nat, i: nat)
    requires
        1 <= layer <= 7,
        i < 128,
        inverse_exponent_ok(layer, i),
    ensures
        ({
            let h = ntt_layer_len(layer) / 2;
            let twiddle = ntt_twiddle((pow2(layer) - 1 - i / (2 * h)) as nat);
            zq_pow(inverse_ntt_point(i), h) == if i % (2 * h) < h {
                zq_sub(zq(0), twiddle)
            } else {
                twiddle
            }
        }),
{
    let h = ntt_layer_len(layer) / 2;
    let e = (256nat - (2 * reverse_bits(i, 7) + 1)) as nat;
    let twiddle = reverse_bits((pow2(layer) - 1 - i / (2 * h)) as nat, 7);
    zq_pow_mul(mlkem_ntt_root(), e, h);
    root_pow_mod(e * h);
    root_pow_mod(twiddle);
    root_pow_mod(twiddle + 128);
    root_pow_half(twiddle);
}

/// t * (y - x) = (-t) * x + t * y
proof fn difference_product(x: Zq, y: Zq, t: Zq)
    ensures
        zq_mul(t, zq_sub(y, x)) == zq_add(zq_mul(zq_sub(zq(0), t), x), zq_mul(t, y)),
{
    zq_mul_commutes(t, zq_sub(y, x));
    zq_mul_distributes_sub(y, x, t);
    zq_mul_commutes(t, y);
    zq_mul_commutes(x, t);
    let ty = zq_mul(t, y);
    let nx = zq_mul(zq_sub(zq(0), t), x);
    subtract_product(ty, t, x);
    zq_add_commutes(ty, nx);
}

/// The sums for the second half of a block of the result
proof fn inverse_sum_second_half(f_hat: Seq<Zq>, parity: nat, layer: nat, block: nat, j: nat)
    requires
        1 <= layer <= 7,
        block < ntt_layer_block_count(layer),
    ensures
        ({
            let h = ntt_layer_len(layer) / 2;
            let first = block * ntt_layer_len(layer);
            inverse_sum(f_hat, parity, first, h + h, h + j) == zq_mul(
                ntt_twiddle((pow2(layer) - 1 - block) as nat),
                zq_sub(
                    inverse_sum(f_hat, parity, first + h, h, j),
                    inverse_sum(f_hat, parity, first, h, j),
                ),
            )
        }),
{
    hide(zq_add);
    hide(zq_sub);
    hide(zq_mul);
    hide(zq_pow);
    hide(reverse_bits);
    hide(inverse_ntt_point);
    let len = ntt_layer_len(layer);
    let h = len / 2;
    let first = block * len;
    let twiddle = ntt_twiddle((pow2(layer) - 1 - block) as nat);
    ntt_layer_geometry(layer);
    assert(first + len <= 128) by (nonlinear_arith)
        requires
            block + 1 <= ntt_layer_block_count(layer),
            ntt_layer_block_count(layer) * (2 * len) == 256,
            first == block * len,
    ;
    assert forall|i: nat| first <= i < first + len implies
        zq_pow(#[trigger] inverse_ntt_point(i), h) == if i < first + h {
            zq_sub(zq(0), twiddle)
        } else {
            twiddle
        } by {
        lemma_fundamental_div_mod_converse(i as int, len as int, block as int, i - first);
        inverse_point_power(layer, i);
    }
    inverse_sum_append(f_hat, parity, first, h, h, h + j);
    inverse_sum_shift(f_hat, parity, first, h, j, h, zq_sub(zq(0), twiddle));
    inverse_sum_shift(f_hat, parity, first + h, h, j, h, twiddle);
    difference_product(
        inverse_sum(f_hat, parity, first, h, j),
        inverse_sum(f_hat, parity, first + h, h, j),
        twiddle,
    );
}

pub(crate) proof fn inverse_ntt_stage_step(f_hat: Seq<Zq>, layer: nat)
    requires
        1 <= layer <= 7,
    ensures
        inverse_layer(inverse_ntt_stage(f_hat, layer), layer)
            == inverse_ntt_stage(f_hat, (layer - 1) as nat),
{
    hide(zq_add);
    hide(zq_sub);
    hide(zq_mul);
    hide(zq_pow);
    hide(reverse_bits);
    reveal(inverse_ntt_stage);
    let before = inverse_ntt_stage(f_hat, layer);
    let after = inverse_ntt_stage(f_hat, (layer - 1) as nat);
    let len = ntt_layer_len(layer) as int;
    let h = (len / 2) as nat;
    ntt_layer_geometry(layer);
    assert(len == 2 * h);
    assert forall|k: int| 0 <= k < 256 implies
        #[trigger] inverse_layer(before, layer)[k] == after[k] by {
        half_blocks(k, len);
        let block = k / (2 * len);
        let parity = (k % 2) as nat;
        let first = (block * len) as nat;
        let j = (k % len / 2) as nat;
        assert((2 * block) * h == block * len) by (nonlinear_arith)
            requires
                len == 2 * h,
        ;
        assert((2 * block + 1) * h == block * len + h) by (nonlinear_arith)
            requires
                len == 2 * h,
        ;
        if k % (2 * len) < len {
            inverse_sum_append(f_hat, parity, first, h, h, j);
        } else {
            inverse_sum_second_half(f_hat, parity, layer, block as nat, j);
        }
    }
    assert(inverse_layer(before, layer) =~= after);
}

/// Before the first layer, the sums have one term.
pub(crate) proof fn inverse_ntt_stage_start(f_hat: Seq<Zq>)
    requires
        f_hat.len() == 256,
        forall|k: int| 0 <= k < 256 ==> #[trigger] f_hat[k] == zq(f_hat[k].residue),
    ensures
        inverse_ntt_stage(f_hat, 7) == f_hat,
{
    reveal(inverse_ntt_stage);
    ntt_layer_geometry(7);
    assert forall|k: int| 0 <= k < 256 implies
        #[trigger] inverse_ntt_stage(f_hat, 7)[k] == f_hat[k] by {
        let i = (k / 2) as nat;
        let x = f_hat[k];
        reveal_with_fuel(inverse_sum, 2);
        zq_mul_one(x);
        zq_add_refines(0, x.residue);
    }
    assert(inverse_ntt_stage(f_hat, 7) =~= f_hat);
}

proof fn inverse_ntt_sum_from(f_hat: Seq<Zq>, parity: nat, count: nat, j: nat)
    ensures
        inverse_ntt_sum(f_hat, parity, count, j) == inverse_sum(f_hat, parity, 0, count, j),
    decreases count,
{
    if count > 0 {
        inverse_ntt_sum_from(f_hat, parity, (count - 1) as nat, j);
    }
}

/// Seven layers are the sums of the inverse NTT of FIPS 203.
pub(crate) proof fn inverse_ntt_stage_end(f_hat: Seq<Zq>, k: int)
    requires
        0 <= k < 256,
    ensures
        inverse_ntt_stage(f_hat, 0)[k]
            == inverse_ntt_sum(f_hat, (k % 2) as nat, 128, (k / 2) as nat),
{
    reveal(inverse_ntt_stage);
    assert(ntt_layer_len(0) == 256) by (compute_only);
    inverse_ntt_sum_from(f_hat, (k % 2) as nat, 128, (k / 2) as nat);
}

} // verus!
