(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Coefficient layouts used by the RV32 ML-KEM forward NTT proofs.          *)
(* ========================================================================= *)

(* The forward implementation computes the seven NTT layers in two loops.
   The first loop applies layers 1-3 to the eight coefficients
   `j + 32 * r` (r < 8) for each j < 32; `rv32_mlkem_ntt_l1 x j r` is the
   value it stores at `j + 32 * r`. The second loop applies layers 4-7 to
   the sixteen coefficients `32 * b + j + 2 * i` (i < 16) for each block
   b < 8 and j < 2; `rv32_mlkem_ntt_l2 y b j i` is the value it stores at
   `32 * b + j + 2 * i` when the first loop has produced `y`.

   `rv32_mlkem_ntt_radix8` and `rv32_mlkem_ntt_radix16` are the butterfly
   networks of one iteration of each loop, written exactly as the assembly
   computes them. `mlkem_ntt_arithmetic.ml` proves that the composition of
   both layouts is the mathematical forward NTT. *)

needs "mlkem_native/riscv32/proofs/mlkem_ntt_shared.ml";;

let rv32_mlkem_ntt_radix8 = define
 `rv32_mlkem_ntt_radix8 (c:num->int32) (f:num->int32) =
    let a0 = word_add (f 0) (plantard (c 0) (f 4))
    and a4 = word_sub (f 0) (plantard (c 0) (f 4))
    and a1 = word_add (f 1) (plantard (c 0) (f 5))
    and a5 = word_sub (f 1) (plantard (c 0) (f 5))
    and a2 = word_add (f 2) (plantard (c 0) (f 6))
    and a6 = word_sub (f 2) (plantard (c 0) (f 6))
    and a3 = word_add (f 3) (plantard (c 0) (f 7))
    and a7 = word_sub (f 3) (plantard (c 0) (f 7)) in
    let b0 = word_add a0 (plantard (c 1) a2)
    and b2 = word_sub a0 (plantard (c 1) a2)
    and b1 = word_add a1 (plantard (c 1) a3)
    and b3 = word_sub a1 (plantard (c 1) a3)
    and b4 = word_add a4 (plantard (c 2) a6)
    and b6 = word_sub a4 (plantard (c 2) a6)
    and b5 = word_add a5 (plantard (c 2) a7)
    and b7 = word_sub a5 (plantard (c 2) a7) in
    [word_add b0 (plantard (c 3) b1); word_sub b0 (plantard (c 3) b1);
     word_add b2 (plantard (c 4) b3); word_sub b2 (plantard (c 4) b3);
     word_add b4 (plantard (c 5) b5); word_sub b4 (plantard (c 5) b5);
     word_add b6 (plantard (c 6) b7); word_sub b6 (plantard (c 6) b7)]`;;

let rv32_mlkem_ntt_radix16 = define
 `rv32_mlkem_ntt_radix16 (c:num->int32) (f:num->int32) =
    let a0 = word_add (f 0) (plantard (c 0) (f 8))
    and a8 = word_sub (f 0) (plantard (c 0) (f 8))
    and a1 = word_add (f 1) (plantard (c 0) (f 9))
    and a9 = word_sub (f 1) (plantard (c 0) (f 9))
    and a2 = word_add (f 2) (plantard (c 0) (f 10))
    and a10 = word_sub (f 2) (plantard (c 0) (f 10))
    and a3 = word_add (f 3) (plantard (c 0) (f 11))
    and a11 = word_sub (f 3) (plantard (c 0) (f 11))
    and a4 = word_add (f 4) (plantard (c 0) (f 12))
    and a12 = word_sub (f 4) (plantard (c 0) (f 12))
    and a5 = word_add (f 5) (plantard (c 0) (f 13))
    and a13 = word_sub (f 5) (plantard (c 0) (f 13))
    and a6 = word_add (f 6) (plantard (c 0) (f 14))
    and a14 = word_sub (f 6) (plantard (c 0) (f 14))
    and a7 = word_add (f 7) (plantard (c 0) (f 15))
    and a15 = word_sub (f 7) (plantard (c 0) (f 15)) in
    let b0 = word_add a0 (plantard (c 1) a4)
    and b4 = word_sub a0 (plantard (c 1) a4)
    and b1 = word_add a1 (plantard (c 1) a5)
    and b5 = word_sub a1 (plantard (c 1) a5)
    and b2 = word_add a2 (plantard (c 1) a6)
    and b6 = word_sub a2 (plantard (c 1) a6)
    and b3 = word_add a3 (plantard (c 1) a7)
    and b7 = word_sub a3 (plantard (c 1) a7)
    and b8 = word_add a8 (plantard (c 2) a12)
    and b12 = word_sub a8 (plantard (c 2) a12)
    and b9 = word_add a9 (plantard (c 2) a13)
    and b13 = word_sub a9 (plantard (c 2) a13)
    and b10 = word_add a10 (plantard (c 2) a14)
    and b14 = word_sub a10 (plantard (c 2) a14)
    and b11 = word_add a11 (plantard (c 2) a15)
    and b15 = word_sub a11 (plantard (c 2) a15) in
    let d0 = word_add b0 (plantard (c 3) b2)
    and d2 = word_sub b0 (plantard (c 3) b2)
    and d1 = word_add b1 (plantard (c 3) b3)
    and d3 = word_sub b1 (plantard (c 3) b3)
    and d4 = word_add b4 (plantard (c 4) b6)
    and d6 = word_sub b4 (plantard (c 4) b6)
    and d5 = word_add b5 (plantard (c 4) b7)
    and d7 = word_sub b5 (plantard (c 4) b7)
    and d8 = word_add b8 (plantard (c 5) b10)
    and d10 = word_sub b8 (plantard (c 5) b10)
    and d9 = word_add b9 (plantard (c 5) b11)
    and d11 = word_sub b9 (plantard (c 5) b11)
    and d12 = word_add b12 (plantard (c 6) b14)
    and d14 = word_sub b12 (plantard (c 6) b14)
    and d13 = word_add b13 (plantard (c 6) b15)
    and d15 = word_sub b13 (plantard (c 6) b15) in
    [word_add d0 (plantard (c 7) d1); word_sub d0 (plantard (c 7) d1);
     word_add d2 (plantard (c 8) d3); word_sub d2 (plantard (c 8) d3);
     word_add d4 (plantard (c 9) d5); word_sub d4 (plantard (c 9) d5);
     word_add d6 (plantard (c 10) d7); word_sub d6 (plantard (c 10) d7);
     word_add d8 (plantard (c 11) d9); word_sub d8 (plantard (c 11) d9);
     word_add d10 (plantard (c 12) d11); word_sub d10 (plantard (c 12) d11);
     word_add d12 (plantard (c 13) d13); word_sub d12 (plantard (c 13) d13);
     word_add d14 (plantard (c 14) d15); word_sub d14 (plantard (c 14) d15)]`;;

let rv32_mlkem_ntt_l1 = define
 `rv32_mlkem_ntt_l1 (x:num->int16) j r =
    word_zx (EL r (rv32_mlkem_ntt_radix8
                    (\k. iword(EL k rv32_mlkem_ntt_zetas))
                    (\k. word_sx (x (j + 32 * k))))):int16`;;

(* The fifteen twiddles of block b of the second loop. *)
let rv32_mlkem_ntt_tw = define
 `rv32_mlkem_ntt_tw b k:int32 = iword(EL (7 + 15 * b + k) rv32_mlkem_ntt_zetas)`;;

let rv32_mlkem_ntt_l2 = define
 `rv32_mlkem_ntt_l2 (y:num->int16) b j i =
    word_zx (EL i (rv32_mlkem_ntt_radix16 (rv32_mlkem_ntt_tw b)
                    (\k. word_sx (y (32 * b + j + 2 * k))))):int16`;;

(* Expand one layout value on the right of the goal. *)
let RV32_NTT_L1_EXPAND_TAC =
  REWRITE_TAC[rv32_mlkem_ntt_l1; rv32_mlkem_ntt_radix8] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[rv32_mlkem_ntt_zetas] THEN CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_IWORD_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[ADD_CLAUSES];;

let RV32_NTT_L2_EXPAND_TAC =
  REWRITE_TAC[rv32_mlkem_ntt_l2; rv32_mlkem_ntt_radix16] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV);;

(* Expand one layout value completely, with numeric twiddles, for the
   arithmetic proof. *)
let RV32_NTT_L1_EXPAND_CONV =
  GEN_REWRITE_CONV I [rv32_mlkem_ntt_l1] THENC
  REWRITE_CONV[rv32_mlkem_ntt_radix8] THENC
  TOP_DEPTH_CONV let_CONV THENC ONCE_DEPTH_CONV EL_CONV THENC
  TOP_DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV THENC
  REWRITE_CONV[rv32_mlkem_ntt_zetas] THENC ONCE_DEPTH_CONV EL_CONV THENC
  ONCE_DEPTH_CONV WORD_IWORD_CONV THENC REWRITE_CONV[WORD_ZX_32_16_SX];;

let RV32_NTT_L2_EXPAND_CONV =
  GEN_REWRITE_CONV I [rv32_mlkem_ntt_l2] THENC
  REWRITE_CONV[rv32_mlkem_ntt_radix16; rv32_mlkem_ntt_tw] THENC
  TOP_DEPTH_CONV let_CONV THENC ONCE_DEPTH_CONV EL_CONV THENC
  TOP_DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV THENC
  REWRITE_CONV[rv32_mlkem_ntt_zetas] THENC ONCE_DEPTH_CONV EL_CONV THENC
  ONCE_DEPTH_CONV WORD_IWORD_CONV THENC REWRITE_CONV[WORD_ZX_32_16_SX];;

(* The second loop reads the first loop's output in its own layout. *)
let RV32_NTT_MOD_DIV_32 = prove
 (`!c k q. k < 2 /\ q < 16
           ==> (32 * c + k + 2 * q) MOD 32 = k + 2 * q /\
               (32 * c + k + 2 * q) DIV 32 = c`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `c:num`;
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `k + 2 * q`] THEN
  ASM_ARITH_TAC);;

let RV32_NTT_INDEX_SPLIT = prove
 (`!i. i < 256
       ==> i DIV 32 < 8 /\ i MOD 2 < 2 /\ (i MOD 32) DIV 2 < 16 /\
           32 * (i DIV 32) + i MOD 2 + 2 * ((i MOD 32) DIV 2) = i`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;
