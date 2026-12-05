// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Verus-only definitions for the proof. Cargo builds do not compile this
//! file.

use core::marker::PhantomData;
use vstd::prelude::*;
use vstd::raw_ptr::{MemContents, PointsTo, Provenance};

verus! {

/// Rust lays out `[u8; N]` as `N` consecutive bytes. Rust rejects array
/// types larger than `isize::MAX` bytes.
#[verifier::external_body]
pub proof fn size_of_byte_array<const N: usize>()
    requires
        N <= isize::MAX,
    ensures
        size_of::<[u8; N]>() == N,
{
}

/// The byte ranges `[a, a + n)` and `[b, b + m)` do not overlap. This is the
/// pairwise part of CBMC's `memory_no_alias`.
pub open spec fn ranges_disjoint(a: usize, n: usize, b: usize, m: usize) -> bool {
    a + n <= b || b + m <= a
}

pub open spec fn zeroized<const N: usize>(contents: MemContents<[u8; N]>) -> bool {
    contents.is_init() && forall|i: int| 0 <= i < N ==> contents.value()@[i] == 0
}

/// `array_unchanged_or_zeroized_u8` from the CBMC contracts.
pub open spec fn unchanged_or_zeroized<const N: usize>(
    before: MemContents<[u8; N]>,
    after: MemContents<[u8; N]>,
) -> bool {
    after == before || zeroized(after)
}

/// `p` is the pointer of the shared permission `perm`: the same address and
/// the same provenance.
pub open spec fn ptr_is_ref<const N: usize>(perm: &PointsTo<[u8; N]>, p: *const u8) -> bool {
    perm.ptr()@.addr == p@.addr && perm.ptr()@.provenance == p@.provenance
}

/// Exclusive permission for the `N` bytes behind one `&'a mut [u8; N]`.
///
/// It carries the lifetime of the borrow, and its fields are private, so it
/// cannot outlive its array or be moved to another one. vstd's own
/// `&'a mut PointsTo` would not do: a `PointsTo` has no lifetime, so ghost
/// code could swap one into a longer-lived slot.
pub tracked struct BytesMut<'a, const N: usize> {
    tracked perm: PointsTo<[u8; N]>,
    ghost borrow: PhantomData<&'a mut [u8; N]>,
}

impl<'a, const N: usize> BytesMut<'a, N> {
    /// `p` is this permission's pointer: the same address and the same
    /// provenance.
    pub open spec fn ptr_is(&self, p: *mut u8) -> bool {
        self.addr() == p@.addr && self.provenance() == p@.provenance
    }

    pub closed spec fn addr(&self) -> usize {
        self.perm.ptr()@.addr
    }

    pub closed spec fn provenance(&self) -> Provenance {
        self.perm.ptr()@.provenance
    }

    pub closed spec fn contents(&self) -> MemContents<[u8; N]> {
        self.perm.opt_value()
    }

    /// The memory of an exclusive permission does not overlap the memory of
    /// any other permission.
    pub proof fn disjoint_mut<'b, const M: usize>(tracked &mut self, tracked other: &BytesMut<'b, M>)
        requires
            0 < N <= isize::MAX,
            0 < M <= isize::MAX,
        ensures
            final(self).addr() == old(self).addr(),
            final(self).provenance() == old(self).provenance(),
            final(self).contents() == old(self).contents(),
            ranges_disjoint(final(self).addr(), N, other.addr(), M),
    {
        size_of_byte_array::<N>();
        size_of_byte_array::<M>();
        self.perm.is_disjoint(&other.perm);
    }

    pub proof fn disjoint_ref<const M: usize>(tracked &mut self, tracked other: &PointsTo<[u8; M]>)
        requires
            0 < N <= isize::MAX,
            0 < M <= isize::MAX,
        ensures
            final(self).addr() == old(self).addr(),
            final(self).provenance() == old(self).provenance(),
            final(self).contents() == old(self).contents(),
            ranges_disjoint(final(self).addr(), N, other.ptr()@.addr, M),
    {
        size_of_byte_array::<N>();
        size_of_byte_array::<M>();
        self.perm.is_disjoint(other);
    }

    /// A shared view of this permission, for an input that C only reads.
    pub proof fn borrow<'b>(tracked &'b self) -> (tracked r: &'b PointsTo<[u8; N]>)
        ensures
            r.ptr()@.addr == self.addr(),
            r.ptr()@.provenance == self.provenance(),
            r.opt_value() == self.contents(),
    {
        &self.perm
    }
}

}
