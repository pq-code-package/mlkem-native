// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The top-level correctness theorems: what the Rust code computes, in terms of
// the specifications in specs/.
//
// Each theorem is a function that only calls the code in question; Verus proves
// its postcondition. To understand a theorem, read the specifications it names,
// the definitions below, and assumptions/ for what is taken on trust.
//
// The first part covers ML-KEM. The theorems at the end cover the NTT and its
// inverse; the AVX2 backend stores the result of the NTT in another order than
// FIPS 203. All theorems hold for all backends.

use crate::Error;
use crate::assumptions::{backend, hol_light::avx_order};
use crate::lemmas::ntt_order::polynomial_from_ntt_order;
use crate::lemmas::polynomial::*;
use crate::poly::{poly_invntt_tomont, poly_ntt, Poly};
use crate::specs::algebra::*;
use crate::specs::fips203::mlkem::*;
use crate::specs::fips203::ntt::{NTT_inverse, NTT};
use crate::specs::fips203::pke::{ek_seed, keygen_seed, sampling_terminates};
use vstd::prelude::*;

verus! {

// =============================================================================
// ML-KEM
// =============================================================================

/// The content of a zeroized buffer
pub open spec fn zeros(n: nat) -> Seq<u8> {
    Seq::new(n, |i: int| 0u8)
}

} // verus!

// The theorems are the same for each parameter set. The arguments of the macro,
// at its end, are the parameters in FIPS 203, Table 2, and the sizes in Table 3:
// `ek` for the encapsulation key, `dk` for the decapsulation key, and `ct` for the
// ciphertext. In the code, these keys are called public and secret key.
macro_rules! mlkem_correct {
    (
        $level:ident, k = $k:tt, eta1 = $eta1:tt, eta2 = $eta2:tt, du = $du:tt, dv = $dv:tt,
        ek = $ek:tt, dk = $dk:tt, ct = $ct:tt
    ) => {
        mod $level {
            use super::*;
            use crate::$level as code;

            verus! {

            /// `kem_keypair_derand` computes FIPS 203, Algorithm 16, where the
            /// coins are d and z. It can only fail with the feature `pct`: if the
            /// pairwise consistency test fails, or if it does not get random bytes.
            /// Then, it clears both keys.
            fn keygen_derand_correct(
                ek: &mut [u8; $ek],
                dk: &mut [u8; $dk],
                coins: &[u8; 64],
            ) -> (result: Result<(), Error>)
                requires
                    sampling_terminates::<$k>(keygen_seed::<$k>(coins@.subrange(0, 32))),
                ensures
                    result is Ok ==> ({
                        let (d, z) = (coins@.subrange(0, 32), coins@.subrange(32, 64));
                        (final(ek)@, final(dk)@) == ML_KEM_KeyGen_internal::<$k>(d, z, $eta1)
                    }),
                    result matches Err(error) ==> {
                        &&& cfg!(feature = "pct")
                        &&& error == Error::PctFail || error == Error::RngFail
                        &&& final(ek)@ == zeros($ek) && final(dk)@ == zeros($dk)
                    },
            {
                code::kem_keypair_derand(ek, dk, coins)
            }

            /// `kem_keypair` computes FIPS 203, Algorithm 16, for some d and z. It
            /// gets them from the application; nothing is claimed about their
            /// distribution. It fails if the application cannot supply them, and,
            /// with the feature `pct`, if the pairwise consistency test fails. Then,
            /// it leaves both keys as they are, or clears both.
            ///
            /// The code is only proved to return if sampling ends. Which d it gets is
            /// not known in advance. Hence, this theorem has to assume that sampling
            /// ends for every d. `keygen_derand_correct` only assumes it for the d in
            /// question.
            fn keygen_correct(ek: &mut [u8; $ek], dk: &mut [u8; $dk]) -> (result: Result<(), Error>)
                requires
                    forall|d: Seq<u8>| d.len() == 32 ==>
                        sampling_terminates::<$k>(#[trigger] keygen_seed::<$k>(d)),
                ensures
                    result is Ok ==> exists|d: Seq<u8>, z: Seq<u8>| {
                        &&& d.len() == 32
                        &&& z.len() == 32
                        &&& (final(ek)@, final(dk)@)
                            == #[trigger] ML_KEM_KeyGen_internal::<$k>(d, z, $eta1)
                    },
                    result matches Err(error) ==> {
                        &&& error == Error::RngFail
                            || cfg!(feature = "pct") && error == Error::PctFail
                        &&& final(ek)@ == old(ek)@ && final(dk)@ == old(dk)@
                            || final(ek)@ == zeros($ek) && final(dk)@ == zeros($dk)
                    },
            {
                code::kem_keypair(ek, dk)
            }

            /// `kem_check_pk` runs the modulus check of FIPS 203, Section 7.2.
            fn check_pk_correct(ek: &[u8; $ek]) -> (result: Result<(), Error>)
                ensures
                    result == if encapsulation_key_check::<$k>(ek@) {
                        Ok::<(), Error>(())
                    } else {
                        Err(Error::InvalidPublicKey)
                    },
            {
                code::kem_check_pk(ek)
            }

            /// `kem_enc_derand` runs the modulus check. If it succeeds, it
            /// computes FIPS 203, Algorithm 17. Otherwise, it leaves the outputs as
            /// they are.
            fn encaps_derand_correct(
                ct: &mut [u8; $ct],
                ss: &mut [u8; 32],
                ek: &[u8; $ek],
                m: &[u8; 32],
            ) -> (result: Result<(), Error>)
                requires
                    encapsulation_key_check::<$k>(ek@) ==>
                        sampling_terminates::<$k>(ek_seed::<$k>(ek@)),
                ensures
                    result == if encapsulation_key_check::<$k>(ek@) {
                        Ok::<(), Error>(())
                    } else {
                        Err(Error::InvalidPublicKey)
                    },
                    result is Ok ==> (final(ss)@, final(ct)@) == ML_KEM_Encaps_internal::<$k>(
                        ek@, m@, $eta1, $eta2, $du, $dv),
                    result is Err ==> final(ct)@ == old(ct)@ && final(ss)@ == old(ss)@,
            {
                code::kem_enc_derand(ct, ss, ek, m)
            }

            /// `kem_enc` does the same for some m, which it gets from the
            /// application. It returns `RngFail` if the application cannot supply it.
            fn encaps_correct(
                ct: &mut [u8; $ct],
                ss: &mut [u8; 32],
                ek: &[u8; $ek],
            ) -> (result: Result<(), Error>)
                requires
                    encapsulation_key_check::<$k>(ek@) ==>
                        sampling_terminates::<$k>(ek_seed::<$k>(ek@)),
                ensures
                    result is Ok || result == Err::<(), Error>(Error::RngFail)
                        || result == Err::<(), Error>(Error::InvalidPublicKey)
                            && !encapsulation_key_check::<$k>(ek@),
                    result is Ok ==> encapsulation_key_check::<$k>(ek@),
                    result is Ok ==> exists|m: Seq<u8>| {
                        &&& m.len() == 32
                        &&& (final(ss)@, final(ct)@) == #[trigger] ML_KEM_Encaps_internal::<$k>(
                            ek@, m, $eta1, $eta2, $du, $dv)
                    },
                    result is Err ==> final(ct)@ == old(ct)@ && final(ss)@ == old(ss)@,
            {
                code::kem_enc(ct, ss, ek)
            }

            /// `kem_check_sk` runs the hash check of FIPS 203, Section 7.3.
            fn check_sk_correct(dk: &[u8; $dk]) -> (result: Result<(), Error>)
                ensures
                    result == if decapsulation_key_check::<$k>(dk@) {
                        Ok::<(), Error>(())
                    } else {
                        Err(Error::InvalidSecretKey)
                    },
            {
                code::kem_check_sk(dk)
            }

            /// `kem_dec` runs the hash check. If it succeeds, it computes FIPS 203,
            /// Algorithm 18, which returns the rejection key J(z || c) if the
            /// ciphertext c is not valid. If the hash check fails, it leaves the
            /// output as it is.
            fn decaps_correct(
                ss: &mut [u8; 32],
                ct: &[u8; $ct],
                dk: &[u8; $dk],
            ) -> (result: Result<(), Error>)
                requires
                    decapsulation_key_check::<$k>(dk@) ==>
                        sampling_terminates::<$k>(dk_seed::<$k>(dk@)),
                ensures
                    result == if decapsulation_key_check::<$k>(dk@) {
                        Ok::<(), Error>(())
                    } else {
                        Err(Error::InvalidSecretKey)
                    },
                    result is Ok ==> final(ss)@ == ML_KEM_Decaps_internal::<$k>(
                        dk@, ct@, $eta1, $eta2, $du, $dv),
                    result is Err ==> final(ss)@ == old(ss)@,
            {
                code::kem_dec(ss, ct, dk)
            }

            } // verus!
        }
    };
}

mlkem_correct!(
    mlkem512, k = 2, eta1 = 3, eta2 = 2, du = 10, dv = 4, ek = 800, dk = 1632, ct = 768
);
mlkem_correct!(
    mlkem768, k = 3, eta1 = 2, eta2 = 2, du = 10, dv = 4, ek = 1184, dk = 2400, ct = 1088
);
mlkem_correct!(
    mlkem1024, k = 4, eta1 = 2, eta2 = 2, du = 11, dv = 5, ek = 1568, dk = 3168, ct = 1568
);

verus! {

// =============================================================================
// NTT
// =============================================================================

/// The index at which the code stores the coefficient that has index `i` in
/// FIPS 203, in NTT domain
pub(crate) open spec fn ntt_slot(custom_order: bool, i: int) -> int {
    if custom_order { avx_order(i as nat) as int } else { i }
}

/// `f` holds the coefficients of `p`, modulo q.
pub(crate) open spec fn represents(f: Poly, p: Polynomial) -> bool {
    &&& p.valid()
    &&& forall|i: int| 0 <= i < 256 ==>
        zq(f.coeffs@[i] as int) == #[trigger] p.coefficients[i]
}

/// `f` holds the coefficients of `p`, which is in NTT domain, modulo q. The
/// AVX2 backend stores them in another order than FIPS 203; see `ntt_slot`.
pub(crate) open spec fn represents_ntt(f: Poly, p: Polynomial) -> bool {
    &&& p.valid()
    &&& forall|i: int| 0 <= i < 256 ==>
        zq(f.coeffs@[ntt_slot(backend::custom_ntt_order(), i)] as int)
            == #[trigger] p.coefficients[i]
}

/// `f` holds the coefficients of `p`, multiplied by 2^16, modulo q.
pub(crate) open spec fn represents_montgomery(f: Poly, p: Polynomial) -> bool {
    &&& p.valid()
    &&& forall|i: int| 0 <= i < 256 ==>
        zq(f.coeffs@[i] as int)
            == zq_mul(#[trigger] p.coefficients[i], zq(65536))
}

/// All coefficients of `f` are smaller than `bound` in absolute value.
pub(crate) open spec fn bounded(f: Poly, bound: int) -> bool {
    forall|i: int| 0 <= i < 256 ==> -bound < #[trigger] f.coeffs@[i] < bound
}

/// `poly_ntt` computes FIPS 203, Algorithm 9.
fn ntt_correct(f: &mut Poly, Ghost(p): Ghost<Polynomial>)
    requires
        represents(*old(f), p),
        bounded(*old(f), 3329),
    ensures
        represents_ntt(*final(f), NTT(p)),
        bounded(*final(f), 8int * 3329),
{
    proof {
        assert(polynomial_from_i16(f.coeffs@).coefficients =~= p.coefficients);
    }
    poly_ntt(f);
    proof {
        reveal(polynomial_from_ntt_order);
        let result = polynomial_from_ntt_order(
            backend::custom_ntt_order(),
            f.coeffs@,
        );
        assert forall|i: int| 0 <= i < 256 implies
            zq(f.coeffs@[ntt_slot(backend::custom_ntt_order(), i)] as int)
                == #[trigger] NTT(p).coefficients[i] by {
            assert(result.coefficients[i] == NTT(p).coefficients[i]);
        }
    }
}

/// `poly_invntt_tomont` computes FIPS 203, Algorithm 10, and multiplies the
/// result by 2^16. This cancels the factor from the base multiplication.
fn inverse_ntt_correct(f: &mut Poly, Ghost(p): Ghost<Polynomial>)
    requires
        represents_ntt(*old(f), p),
    ensures
        represents_montgomery(*final(f), NTT_inverse(p)),
        bounded(*final(f), 8int * 3329),
{
    proof {
        reveal(polynomial_from_ntt_order);
        assert(polynomial_from_ntt_order(
            backend::custom_ntt_order(),
            f.coeffs@,
        ).coefficients =~= p.coefficients);
    }
    poly_invntt_tomont(f);
    proof {
        assert forall|i: int| 0 <= i < 256 implies
            zq(f.coeffs@[i] as int)
                == zq_mul(#[trigger] NTT_inverse(p).coefficients[i], zq(65536)) by {
            assert(polynomial_from_i16(f.coeffs@).coefficients[i]
                == zq(f.coeffs@[i] as int));
        }
    }
}

} // verus!
