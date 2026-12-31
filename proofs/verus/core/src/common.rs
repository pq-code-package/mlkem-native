// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Error codes, subarrays and hooks for constant-time testing; mirrors
//! `mlkem/src/common.h`.

/// Why a function failed. The values are those of `MLK_ERR_XXX` in C; the
/// names are those of `rust-bind/`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[repr(i32)]
#[non_exhaustive]
pub enum Error {
    /// A slice passed to `import` or `try_from` has the wrong length. Not
    /// used in C, which takes arrays only.
    InvalidLength = 1,
    /// An allocation failed. Not returned at present, as all buffers are on
    /// the stack.
    OutOfMemory = -2,
    /// The random number generator failed.
    RngFail = -3,
    /// The public key failed the modulus check of FIPS 203, Section 7.2.
    InvalidPublicKey = -4,
    /// The secret key failed the hash check of FIPS 203, Section 7.3.
    InvalidSecretKey = -5,
    /// The pairwise consistency test after key generation failed.
    PctFail = -6,
    /// A FIPS 202 operation failed. Not returned at present, as the
    /// implementation in `fips202/` never fails.
    Fips202Fail = -7,
}

impl core::fmt::Display for Error {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter.write_str(match self {
            Self::InvalidLength => "invalid length",
            Self::OutOfMemory => "allocation failed",
            Self::RngFail => "random number generator failed",
            Self::InvalidPublicKey => "invalid public key",
            Self::InvalidSecretKey => "invalid secret key",
            Self::PctFail => "pairwise consistency test failed",
            Self::Fips202Fail => "FIPS 202 operation failed",
        })
    }
}

impl core::error::Error for Error {}

/// Alignment of large local buffers; `MLK_DEFAULT_ALIGN` in C.
pub(crate) const DEFAULT_ALIGN: usize = 32;

/// Rounds up to a multiple of [`DEFAULT_ALIGN`]; `MLK_ALIGN_UP` in C.
#[allow(clippy::manual_div_ceil)]
pub(crate) const fn align_up(n: usize) -> usize {
    (n + (DEFAULT_ALIGN - 1)) / DEFAULT_ALIGN * DEFAULT_ALIGN
}

/// Access to a part of a byte array as an array of its own. Replaces the
/// pointer arithmetic in the C code: `a + OFF`, passed for a parameter
/// `uint8_t x[LEN]`, is `a.sub::<OFF, LEN>()`, and `a + i * LEN` is
/// `a.chunk::<LEN>(i)`. Both panic if the part is out of range.
pub(crate) trait Subarray<const N: usize> {
    fn sub<const OFF: usize, const LEN: usize>(&self) -> &[u8; LEN];
    fn sub_mut<const OFF: usize, const LEN: usize>(&mut self) -> &mut [u8; LEN];
    fn chunk<const LEN: usize>(&self, i: usize) -> &[u8; LEN];
    fn chunk_mut<const LEN: usize>(&mut self, i: usize) -> &mut [u8; LEN];
}

impl<const N: usize> Subarray<N> for [u8; N] {
    #[inline(always)]
    fn sub<const OFF: usize, const LEN: usize>(&self) -> &[u8; LEN] {
        self[OFF..].first_chunk().unwrap()
    }

    #[inline(always)]
    fn sub_mut<const OFF: usize, const LEN: usize>(&mut self) -> &mut [u8; LEN] {
        self[OFF..].first_chunk_mut().unwrap()
    }

    #[inline(always)]
    fn chunk<const LEN: usize>(&self, i: usize) -> &[u8; LEN] {
        self[i * LEN..].first_chunk().unwrap()
    }

    #[inline(always)]
    fn chunk_mut<const LEN: usize>(&mut self, i: usize) -> &mut [u8; LEN] {
        self[i * LEN..].first_chunk_mut().unwrap()
    }
}

/// Marks data as secret for constant-time testing. No-op at present;
/// `MLK_CT_TESTING_SECRET` in C.
#[cfg(feature = "randomized")]
#[inline(always)]
pub(crate) fn ct_testing_secret(_data: &[u8]) {}

/// Marks data as public for constant-time testing. No-op at present;
/// `MLK_CT_TESTING_DECLASSIFY` in C.
#[inline(always)]
pub(crate) fn ct_testing_declassify(_data: &[u8]) {}
