// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Lemmas for the annotations of compress.rs: what the assumptions about the
// backend mean for the encoding of a polynomial.

use crate::assumptions::{backend, hol_light::*};
use crate::lemmas::bits::*;
use crate::lemmas::compress::round_div_by_addition;
use crate::lemmas::ntt_order::*;
use crate::lemmas::packing::*;
use crate::lemmas::polynomial::*;
use crate::specs::algebra::*;
use crate::specs::fips203::encoding::*;
use vstd::prelude::*;

verus! {

// =============================================================================
// Compression
// =============================================================================

/// HOL Light and FIPS 203 agree on the compression of a coefficient.
proof fn compress_same(d: nat, x: nat)
    requires
        x < 3329,
    ensures
        compress(d, x) == Compress_d(zq(x as int), d),
        compress(d, x) < pow2(d),
{
    pow2_pos(d);
    assert(x * pow2(d) == pow2(d) * x) by (nonlinear_arith);
    round_div_by_addition(pow2(d) * x as int, 3329);
}

proof fn decompress_same(d: nat, x: nat)
    requires
        0 < d,
    ensures
        zq(decompress(d, x) as int) == Decompress_d(x as int, d),
{
    pow2_pos(d);
    round_div_by_addition(3329 * x as int, pow2(d) as int);
}

pub(crate) proof fn compress_native_refines(d: nat, x: Seq<i16>, z: Seq<u8>)
    requires
        0 < d,
        x.len() == 256,
        z.len() == 32 * d,
        forall|i: int| 0 <= i < 256 ==> 0 <= #[trigger] x[i] < 3329,
        compress_post(d, x, z),
    ensures
        z == ByteEncode_d(compress_polynomial(polynomial_from_i16(x), d), d),
{
    let F = compress_polynomial(polynomial_from_i16(x), d);
    let l = x.map_values(|v: i16| compress(d, v as nat));
    assert forall|i: int| 0 <= i < 256 implies #[trigger] l[i] == F[0 + i] && l[i] < pow2(d) by {
        assert(0 <= x[i] < 3329);
        compress_same(d, x[i] as nat);
    }
    encode_whole(F, d, l, z);
}

/// `encode_block` for a single block
proof fn encode_whole(F: Seq<int>, d: nat, t: Seq<nat>, z: Seq<u8>)
    requires
        0 < d,
        F.len() == 256,
        t.len() == 256,
        z.len() == 32 * d,
        forall|k: int| 0 <= k < 256 ==> #[trigger] t[k] == F[0 + k],
        wordlist(d, t),
        num_of_wordlist(8, bytelist(z)) == num_of_wordlist(d, t),
    ensures
        z == ByteEncode_d(F, d),
{
    assert(256 * d == 8 * (32 * d) && 0 * d == 0) by (nonlinear_arith);
    encode_block(F, d, 0, t, 0, z);
    encode_len(F, d);
    assert forall|m: int| 0 <= m < z.len() implies z[m] == ByteEncode_d(F, d)[m] by {
        assert(ByteEncode_d(F, d)[0 + m] == z[m]);
    }
    assert(z =~= ByteEncode_d(F, d));
}

pub(crate) proof fn decompress_native_refines(d: nat, x: Seq<u8>, z: Seq<i16>)
    requires
        0 < d < 12,
        x.len() == 32 * d,
        z.len() == 256,
        decompress_post(d, x, z),
    ensures
        polynomial_from_i16(z) == decompress_polynomial(ByteDecode_d(x, d), d),
        forall|i: int| 0 <= i < 256 ==> 0 <= #[trigger] z[i] < 3329,
{
    let l = Seq::new(256, |i: int| decoded_int(x, d, i) as nat);
    let expected = decompress_polynomial(ByteDecode_d(x, d), d);
    decode_wordlist(x, d);
    assert(num_of_wordlist(d, l) == num_of_wordlist(8, bytelist(x)));
    assert forall|i: int| 0 <= i < 256 implies
        #[trigger] polynomial_from_i16(z).coefficients[i] == expected.coefficients[i] by {
        assert(z[i] == decompress(d, l[i]));
        assert(l[i] == decoded_int(x, d, i));
        decompress_same(d, l[i]);
        decode_is_exact(x, d, i);
    }
    assert(polynomial_from_i16(z).coefficients =~= expected.coefficients);
}

// =============================================================================
// Serialization in NTT domain
// =============================================================================

#[cfg(any(mlk_arith_backend_x86_64_default, mlk_arith_backend_aarch64))]
pub(crate) proof fn tobytes_native_refines(x: Seq<i16>, z: Seq<u8>)
    requires
        x.len() == 256,
        z.len() == 384,
        forall|i: int| 0 <= i < 256 ==> 0 <= #[trigger] x[i] < 3329,
        backend::available(),
        backend::tobytes_post(x, z),
    ensures
        z == ByteEncode_d(
            residues(polynomial_from_ntt_order(backend::custom_ntt_order(), x)),
            12,
        ),
{
    #[cfg(mlk_arith_backend_x86_64_default)]
    let l = Seq::new(256, |i: int| x[avx_order(i as nat) as int] as nat);
    #[cfg(mlk_arith_backend_aarch64)]
    let l = x.map_values(|v: i16| (v as int % 4096) as nat);
    let F = residues(polynomial_from_ntt_order(backend::custom_ntt_order(), x));
    reveal(polynomial_from_ntt_order);
    pow2_values();
    assert forall|i: int| 0 <= i < 256 implies #[trigger] l[i] == F[0 + i] && l[i] < 4096 by {
        avx_orders(i as nat);
        assert(0 <= x[ntt_slot(backend::custom_ntt_order(), i)] < 3329);
    }
    encode_whole(F, 12, l, z);
}

#[cfg(any(mlk_arith_backend_x86_64_default, mlk_arith_backend_aarch64))]
pub(crate) proof fn frombytes_native_refines(x: Seq<u8>, z: Seq<i16>)
    requires
        x.len() == 384,
        z.len() == 256,
        backend::available(),
        backend::frombytes_post(x, z),
    ensures
        polynomial_from_ntt_order(backend::custom_ntt_order(), z)
            == polynomial_from_ints(ByteDecode_d(x, 12)),
        forall|i: int| 0 <= i < 256 ==> 0 <= #[trigger] z[i] < 4096,
{
    hide(num_of_wordlist);
    hide(decoded_int);
    hide(avx_order);
    hide(avx_unorder);
    let l = Seq::new(256, |i: int| decoded_int(x, 12, i) as nat);
    let result = polynomial_from_ntt_order(backend::custom_ntt_order(), z);
    let expected = polynomial_from_ints(ByteDecode_d(x, 12));
    decode_wordlist(x, 12);
    assert(num_of_wordlist(12, l) == num_of_wordlist(8, bytelist(x)));
    pow2_values();
    assert forall|i: int| 0 <= i < 256 implies 0 <= #[trigger] z[i] < 4096 by {
        avx_orders(i as nat);
        assert(z[i as nat as int] == z[i]);
    }
    reveal(polynomial_from_ntt_order);
    assert forall|i: int| 0 <= i < 256 implies
        #[trigger] result.coefficients[i] == expected.coefficients[i] by {
        let slot = ntt_slot(backend::custom_ntt_order(), i);
        avx_orders(i as nat);
        assert(z[slot as nat as int] == z[slot]);
        assert(l[i] == decoded_int(x, 12, i));
        decode_is_exact(x, 12, i);
    }
    assert(result.coefficients =~= expected.coefficients);
}

} // verus!
