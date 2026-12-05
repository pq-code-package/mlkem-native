// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Raw pointers to the byte arrays passed to C.
//!
//! Each helper returns the pointer that is passed to C. Under Verus, the same
//! call also returns a permission for the memory of that pointer: a
//! `BytesMut` for an array C may write, vstd's `&'a PointsTo` for one it only
//! reads. Both carry the lifetime of the borrow they came from. A permission
//! records the address and the provenance of its pointer, so a pointer with
//! the right address but another provenance does not match it.
//!
//! Released versions of Verus cannot derive a permission from a reference;
//! these helpers follow `cast_mut_ref_to_ptr` and `shr_ref_points_to` in
//! `vstd::raw_ptr` on the Verus `verify-rustlib` branch. Both are trusted.

#[cfg(verus_keep_ghost)]
use super::proof::{ptr_is_ref, BytesMut};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::raw_ptr::{MemContents, PointsTo};

/// Pointer to an array that C may write, with an exclusive permission.
#[cfg_attr(verus_keep_ghost, verus_spec(ptr =>
    with -> perm: Tracked<BytesMut<'a, N>>
    ensures
        perm@.ptr_is(ptr),
        perm@.contents() == MemContents::Init(*old(bytes)),
))]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
// `'a` is the lifetime of the Verus permission.
#[allow(clippy::needless_lifetimes)]
pub(crate) fn mut_ptr<'a, const N: usize>(bytes: &'a mut [u8; N]) -> *mut u8 {
    proof_with! {|= Tracked::assume_new()}
    bytes.as_mut_ptr()
}

/// Pointer to an array that C only reads, with a shared permission.
#[cfg_attr(verus_keep_ghost, verus_spec(ptr =>
    with -> perm: Tracked<&'a PointsTo<[u8; N]>>
    ensures
        ptr_is_ref(perm@, ptr),
        perm@.opt_value() == MemContents::Init(*bytes),
))]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
// `'a` is the lifetime of the Verus permission.
#[allow(clippy::needless_lifetimes)]
pub(crate) fn shared_ptr<'a, const N: usize>(bytes: &'a [u8; N]) -> *const u8 {
    proof_with! {|= Tracked::assume_new()}
    bytes.as_ptr()
}
