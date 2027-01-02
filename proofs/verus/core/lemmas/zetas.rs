// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

// The table of twiddle factors: a copy of it for use in proofs, and the proof
// by computation that its entries are the powers of zeta in Montgomery form.

use crate::lemmas::montgomery::*;
use crate::lemmas::ntt::*;
use vstd::compute::RangeAll;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn zetas() -> Seq<i16> {
    seq![
        -1044i16, -758i16, -359i16, -1517i16, 1493i16, 1422i16, 287i16, 202i16,
        -171i16, 622i16, 1577i16, 182i16, 962i16, -1202i16, -1474i16, 1468i16,
        573i16, -1325i16, 264i16, 383i16, -829i16, 1458i16, -1602i16, -130i16,
        -681i16, 1017i16, 732i16, 608i16, -1542i16, 411i16, -205i16, -1571i16,
        1223i16, 652i16, -552i16, 1015i16, -1293i16, 1491i16, -282i16, -1544i16,
        516i16, -8i16, -320i16, -666i16, -1618i16, -1162i16, 126i16, 1469i16,
        -853i16, -90i16, -271i16, 830i16, 107i16, -1421i16, -247i16, -951i16,
        -398i16, 961i16, -1508i16, -725i16, 448i16, -1065i16, 677i16, -1275i16,
        -1103i16, 430i16, 555i16, 843i16, -1251i16, 871i16, 1550i16, 105i16,
        422i16, 587i16, 177i16, -235i16, -291i16, -460i16, 1574i16, 1653i16,
        -246i16, 778i16, 1159i16, -147i16, -777i16, 1483i16, -602i16, 1119i16,
        -1590i16, 644i16, -872i16, 349i16, 418i16, 329i16, -156i16, -75i16,
        817i16, 1097i16, 603i16, 610i16, 1322i16, -1285i16, -1465i16, 384i16,
        -1215i16, -136i16, 1218i16, -1335i16, -874i16, 220i16, -1187i16, -1659i16,
        -1185i16, -1530i16, -1278i16, 794i16, -1510i16, -854i16, -870i16, 478i16,
        -108i16, -308i16, 996i16, 991i16, 958i16, -1460i16, 1522i16, 1628i16
    ]
}

spec fn zeta_ok(index: nat) -> bool {
    let zeta = zetas()[index as int];
    -1665 < zeta < 1665 && montgomery_decode(zeta as int) == ntt_twiddle(index)
}

pub(crate) proof fn zetas_entry(index: nat)
    requires
        index < 128,
    ensures
        -1665 < zetas()[index as int] < 1665,
        montgomery_decode(zetas()[index as int] as int) == ntt_twiddle(index),
{
    let ok = |i: int| zeta_ok(i as nat);
    assert((0..128int).all_spec(|i: int| zeta_ok(i as nat))) by (compute_only);
    vstd::compute::all_spec_ensures(0..128int, ok);
    assert(ok(index as int));
}

} // verus!
