// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// Facts about machine integers for the scalar reductions.

use vstd::prelude::*;

verus! {

pub(crate) proof fn exact_arithmetic_shift(
    numerator: i32,
    quotient: i32,
)
    requires
        (numerator & 65535i32) == 0i32,
        quotient == numerator >> 16,
    ensures
        quotient as int * 65536 == numerator as int,
{
    assert(
        (
            (numerator & 65535i32) == 0i32
                && quotient == numerator >> 16
        ) ==> quotient.wrapping_mul(65536i32) == numerator
    ) by (bit_vector);
    assert(
        quotient == numerator >> 16
            ==> (-32768i32 <= quotient <= 32767i32)
    ) by (bit_vector);
    assert(
        -2147483648
            <= quotient as int * 65536
            <= 2147418112
    );
    assert(
        quotient.wrapping_mul(65536i32) as int
            == quotient as int * 65536
    );
    assert(quotient as int * 65536 == numerator as int);
}

pub(crate) proof fn barrett_quotient_bounds(a: i32, t: i32)
    requires
        -32768i32 <= a <= 32767i32,
        t == (
            20159i32.wrapping_mul(a)
                .wrapping_add(33554432i32)
                >> 26
        ),
    ensures
        -10 <= (t as int) <= 10,
        -1665 < a as int - t as int * 3329 < 1665,
{
    assert(
        (
            -32768i32 <= a <= 32767i32
                && t == (
                    20159i32.wrapping_mul(a)
                        .wrapping_add(33554432i32)
                        >> 26
                )
        ) ==> (-10i32 <= t <= 10i32)
    ) by (bit_vector);
    assert(
        (
            -32768i32 <= a <= 32767i32
                && t == (
                    20159i32.wrapping_mul(a)
                        .wrapping_add(33554432i32)
                        >> 26
                )
        ) ==> (
            -1665i32
                < a.wrapping_sub(t.wrapping_mul(3329i32))
                < 1665i32
        )
    ) by (bit_vector);
    let reduced =
        a.wrapping_sub(t.wrapping_mul(3329i32));
    assert(-33290 <= t as int * 3329 <= 33290);
    assert(
        reduced as int == a as int - t as int * 3329
    );
}

} // verus!
