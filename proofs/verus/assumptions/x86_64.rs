// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Assumptions about the x86_64 backend.
//
// The postconditions are those of the theorems in
// proofs/hol_light/x86_64/proofs, named in the comments. HOL Light proves them
// for the machine code, under the calling convention and for buffers that are
// aligned and don't overlap. Verus takes on trust that
//
// - the theorems are transcribed correctly, here and in hol_light.rs, and
// - the functions in native/x86_64/mod.rs pass these buffers and the right
//   constant tables, return `Success` if they ran the assembly, and otherwise
//   return `Fallback` and write nothing.
//
// They panic if a buffer is not aligned. The proofs don't rule this out, as the
// type `[i16; N]` of the arguments doesn't show their alignment.
//
// The assumptions say that a function succeeds exactly if `available()`. This
// describes a build in which build.rs selects the whole backend. The build has
// one switch for all of it, `native_backend_arith`.

use super::hol_light::*;
use super::runtime::cpu_has;
use crate::capability::SysCap;
use crate::native::NativeResult;
use crate::poly::{Poly, PolyMulcache};
use vstd::prelude::*;

verus! {

/// Whether the CPU supports this backend.
pub open spec fn available() -> bool {
    cpu_has(SysCap::X86_64Avx2)
}

/// Whether polynomials in NTT domain are in the custom order.
pub open spec fn custom_ntt_order() -> bool {
    available()
}

/// `MLKEM_NTT_SUBROUTINE_CORRECT` in mlkem_ntt_avx2_asm.ml
pub open spec fn ntt_post(x: Seq<i16>, z: Seq<i16>) -> bool {
    (forall|i: nat| i < 256 ==> -3328 <= #[trigger] x[i as int] <= 3328)
        ==> forall|i: nat| i < 256 ==> {
        &&& congruent(#[trigger] z[i as int] as int, avx2_forward_ntt(ival(x), i))
        &&& -16187 <= z[i as int] <= 16187
    }
}

/// `MLKEM_INTT_SUBROUTINE_CORRECT` in mlkem_intt_avx2_asm.ml
pub open spec fn intt_post(x: Seq<i16>, z: Seq<i16>) -> bool {
    forall|i: nat| i < 256 ==> {
        &&& congruent(#[trigger] z[i as int] as int, avx2_inverse_ntt(ival(x), i))
        &&& -26631 <= z[i as int] <= 26631
    }
}

/// `MLKEM_POLY_MULCACHE_COMPUTE_SUBROUTINE_CORRECT` in
/// mlkem_poly_mulcache_compute_avx2_asm.ml
pub open spec fn mulcache_post(x: Seq<i16>, z: Seq<i16>) -> bool {
    forall|i: nat| i < 128 ==> {
        &&& congruent(#[trigger] z[i as int] as int, avx2_mulcache(ival(x), i))
        &&& -3328 <= z[i as int] <= 3328
    }
}

/// `MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K*_SUBROUTINE_CORRECT` in
/// mlkem_polyvec_basemul_acc_montgomery_cached_k*_avx2_asm.ml
///
/// The vectors are in blocks of 32 coefficients, the caches in blocks of 16.
/// In HOL Light, `a_k i j` is `a(k, 32 * j + i)`, `b_k i j` is
/// `a(k, 32 * j + 16 + i)`, and so on.
#[verifier::opaque]
pub open spec fn basemul_post(
    count: nat,
    a: spec_fn(nat, nat) -> int,
    c: spec_fn(nat, nat) -> int,
    dz: spec_fn(nat, nat) -> int,
    z: Seq<i16>,
) -> bool {
    forall|i: nat, j: nat|
        #![trigger z[(32 * j + i) as int]]
        i < 16 && j < 8 && (forall|k: nat| k < count ==> {
            &&& -4096 <= #[trigger] a(k, 32 * j + i) <= 4096
            &&& -4096 <= a(k, 32 * j + 16 + i) <= 4096
        }) ==> {
            &&& congruent(
                z[(32 * j + i) as int] as int,
                if j % 2 == 0 {
                    accred(count, |k: nat| pmul0(
                        a(k, 32 * j + i),
                        a(k, 32 * j + 16 + i),
                        c(k, 32 * j + i),
                        dz(k, 16 * j + i),
                    ))
                } else {
                    accred(count, |k: nat| pmul0_odd(
                        a(k, 32 * j + i),
                        a(k, 32 * j + 16 + i),
                        c(k, 32 * j + i),
                        dz(k, 16 * j + i),
                    ))
                },
            )
            &&& congruent(
                z[(32 * j + 16 + i) as int] as int,
                accred(count, |k: nat| pmul1(
                    a(k, 32 * j + i),
                    a(k, 32 * j + 16 + i),
                    c(k, 32 * j + i),
                    c(k, 32 * j + 16 + i),
                )),
            )
        }
}

/// `MLKEM_NTTTOBYTES_SUBROUTINE_CORRECT` in mlkem_ntttobytes_avx2_asm.ml
pub open spec fn tobytes_post(x: Seq<i16>, z: Seq<u8>) -> bool {
    (forall|i: int| 0 <= i < 256 ==> 0 <= #[trigger] x[i] < 3329)
        ==> num_of_wordlist(8, bytelist(z)) == num_of_wordlist(
        12,
        Seq::new(256, |i: int| x[avx_order(i as nat) as int] as nat),
    )
}

/// `MLKEM_NTTFROMBYTES_SUBROUTINE_CORRECT` in mlkem_nttfrombytes_avx2_asm.ml
pub open spec fn frombytes_post(x: Seq<u8>, z: Seq<i16>) -> bool {
    forall|l: Seq<nat>|
        l.len() == 256 && wordlist(12, l)
            && #[trigger] num_of_wordlist(12, l)
                == num_of_wordlist(8, bytelist(x))
        ==> forall|i: nat| i < 256 ==>
            #[trigger] z[i as int] == l[avx_unorder(i) as int]
}

pub assume_specification[ crate::native::ntt_native ](
    data: &mut [i16; 256],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> ntt_post(old(data)@, final(data)@),
        result == NativeResult::Fallback ==> final(data)@ == old(data)@,
;

pub assume_specification[ crate::native::intt_native ](
    data: &mut [i16; 256],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> intt_post(old(data)@, final(data)@),
        result == NativeResult::Fallback ==> final(data)@ == old(data)@,
;

pub assume_specification[ crate::native::poly_reduce_native ](
    data: &mut [i16; 256],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> reduce_post(old(data)@, final(data)@),
        result == NativeResult::Fallback ==> final(data)@ == old(data)@,
;

pub assume_specification[ crate::native::poly_tomont_native ](
    data: &mut [i16; 256],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> tomont_post(old(data)@, final(data)@),
        result == NativeResult::Fallback ==> final(data)@ == old(data)@,
;

pub assume_specification[ crate::native::poly_mulcache_compute_native ](
    cache: &mut [i16; 128],
    poly: &[i16; 256],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> mulcache_post(poly@, final(cache)@),
        result == NativeResult::Fallback ==> final(cache)@ == old(cache)@,
;

pub assume_specification[ crate::native::polyvec_basemul_acc_montgomery_cached_k2_native ](
    r: &mut [i16; 256],
    a: &[Poly; 2],
    b: &[Poly; 2],
    b_cache: &[PolyMulcache; 2],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> basemul_post(
            2,
            |k: nat, i: nat| a@[k as int].coeffs@[i as int] as int,
            |k: nat, i: nat| b@[k as int].coeffs@[i as int] as int,
            |k: nat, i: nat| b_cache@[k as int].coeffs@[i as int] as int,
            final(r)@,
        ),
        result == NativeResult::Fallback ==> final(r)@ == old(r)@,
;

pub assume_specification[ crate::native::polyvec_basemul_acc_montgomery_cached_k3_native ](
    r: &mut [i16; 256],
    a: &[Poly; 3],
    b: &[Poly; 3],
    b_cache: &[PolyMulcache; 3],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> basemul_post(
            3,
            |k: nat, i: nat| a@[k as int].coeffs@[i as int] as int,
            |k: nat, i: nat| b@[k as int].coeffs@[i as int] as int,
            |k: nat, i: nat| b_cache@[k as int].coeffs@[i as int] as int,
            final(r)@,
        ),
        result == NativeResult::Fallback ==> final(r)@ == old(r)@,
;

pub assume_specification[ crate::native::polyvec_basemul_acc_montgomery_cached_k4_native ](
    r: &mut [i16; 256],
    a: &[Poly; 4],
    b: &[Poly; 4],
    b_cache: &[PolyMulcache; 4],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> basemul_post(
            4,
            |k: nat, i: nat| a@[k as int].coeffs@[i as int] as int,
            |k: nat, i: nat| b@[k as int].coeffs@[i as int] as int,
            |k: nat, i: nat| b_cache@[k as int].coeffs@[i as int] as int,
            final(r)@,
        ),
        result == NativeResult::Fallback ==> final(r)@ == old(r)@,
;

pub assume_specification[ crate::native::poly_tobytes_native ](
    r: &mut [u8; 384],
    a: &[i16; 256],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> tobytes_post(a@, final(r)@),
        result == NativeResult::Fallback ==> final(r)@ == old(r)@,
;

pub assume_specification[ crate::native::poly_frombytes_native ](
    r: &mut [i16; 256],
    a: &[u8; 384],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> frombytes_post(a@, final(r)@),
        result == NativeResult::Fallback ==> final(r)@ == old(r)@,
;

pub assume_specification[ crate::native::poly_compress_d4_native ](
    r: &mut [u8; 128],
    a: &[i16; 256],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> compress_post(4, a@, final(r)@),
        result == NativeResult::Fallback ==> final(r)@ == old(r)@,
;

pub assume_specification[ crate::native::poly_decompress_d4_native ](
    r: &mut [i16; 256],
    a: &[u8; 128],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> decompress_post(4, a@, final(r)@),
        result == NativeResult::Fallback ==> final(r)@ == old(r)@,
;

pub assume_specification[ crate::native::poly_compress_d5_native ](
    r: &mut [u8; 160],
    a: &[i16; 256],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> compress_post(5, a@, final(r)@),
        result == NativeResult::Fallback ==> final(r)@ == old(r)@,
;

pub assume_specification[ crate::native::poly_decompress_d5_native ](
    r: &mut [i16; 256],
    a: &[u8; 160],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> decompress_post(5, a@, final(r)@),
        result == NativeResult::Fallback ==> final(r)@ == old(r)@,
;

pub assume_specification[ crate::native::poly_compress_d10_native ](
    r: &mut [u8; 320],
    a: &[i16; 256],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> compress_post(10, a@, final(r)@),
        result == NativeResult::Fallback ==> final(r)@ == old(r)@,
;

pub assume_specification[ crate::native::poly_decompress_d10_native ](
    r: &mut [i16; 256],
    a: &[u8; 320],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> decompress_post(10, a@, final(r)@),
        result == NativeResult::Fallback ==> final(r)@ == old(r)@,
;

pub assume_specification[ crate::native::poly_compress_d11_native ](
    r: &mut [u8; 352],
    a: &[i16; 256],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> compress_post(11, a@, final(r)@),
        result == NativeResult::Fallback ==> final(r)@ == old(r)@,
;

pub assume_specification[ crate::native::poly_decompress_d11_native ](
    r: &mut [i16; 256],
    a: &[u8; 352],
) -> (result: NativeResult)
    ensures
        result == NativeResult::Success <==> available(),
        result == NativeResult::Success ==> decompress_post(11, a@, final(r)@),
        result == NativeResult::Fallback ==> final(r)@ == old(r)@,
;

// The elements of `r` from index `n` on are unspecified.
pub assume_specification[ crate::native::rej_uniform_native ](
    r: &mut [i16; 256],
    len: usize,
    buf: &[u8],
) -> (result: Option<usize>)
    ensures
        result is Some <==> available() && len == 256 && buf@.len() % 12 == 0,
        result matches Some(n) ==> n <= 256
            && rej_uniform_post(buf@, final(r)@, n),
        result is None ==> final(r)@ == old(r)@,
;

/// `MLKEM_NTTUNPACK_SUBROUTINE_CORRECT` in mlkem_nttunpack_avx2_asm.ml
pub assume_specification[ crate::native::poly_permute_bitrev_to_custom ](
    data: &mut [i16; 256],
)
    ensures
        available() ==> forall|i: nat| i < 256 ==>
            #[trigger] final(data)@[i as int]
                == old(data)@[avx_unorder(i) as int],
        !available() ==> final(data)@ == old(data)@,
;

} // verus!
