// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The interface of the backends, if there is none. No assumptions: Verus
// checks that the functions in native/default.rs fall back.

use vstd::prelude::*;

verus! {

pub open spec fn available() -> bool {
    false
}

pub open spec fn custom_ntt_order() -> bool {
    false
}

pub open spec fn ntt_post(x: Seq<i16>, z: Seq<i16>) -> bool {
    false
}

pub open spec fn intt_post(x: Seq<i16>, z: Seq<i16>) -> bool {
    false
}

pub open spec fn mulcache_post(x: Seq<i16>, z: Seq<i16>) -> bool {
    false
}

#[verifier::opaque]
pub open spec fn basemul_post(
    count: nat,
    a: spec_fn(nat, nat) -> int,
    b: spec_fn(nat, nat) -> int,
    b_cache: spec_fn(nat, nat) -> int,
    z: Seq<i16>,
) -> bool {
    false
}

} // verus!
