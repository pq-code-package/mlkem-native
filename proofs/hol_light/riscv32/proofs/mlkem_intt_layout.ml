(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Coefficient layouts used by the RV32 ML-KEM inverse NTT proofs.          *)
(* ========================================================================= *)

(* The inverse implementation computes the seven layers in two loops, in the
   opposite order to the forward transform. The first loop applies layers
   7-4 to the sixteen coefficients `32 * b + j + 2 * i` (i < 16) for each
   block b < 8 and j < 2, and reduces the coefficient with i = 0;
   `rv32_mlkem_intt_l1 x b j i` is the value it stores at
   `32 * b + j + 2 * i`. The second loop applies layers 3-1 and the final
   scaling to the eight coefficients `j + 32 * r` (r < 8) for each j < 32;
   `rv32_mlkem_intt_l2 y j r` is the value it stores at `j + 32 * r` when
   the first loop has produced `y`.

   `rv32_mlkem_intt_radix16` and `rv32_mlkem_intt_radix8` are the
   Gentleman-Sande butterfly networks of one iteration of each loop,
   written exactly as the assembly computes them.
   `mlkem_intt_arithmetic.ml` proves that the composition of both layouts is
   the inverse NTT of the C reference. *)

needs "mlkem_native/riscv32/proofs/mlkem_ntt_shared.ml";;

let RV32_MLKEM_INTT_ZETAS_LENGTH = prove
 (`LENGTH rv32_mlkem_intt_zetas = 127`,
  REWRITE_TAC[rv32_mlkem_intt_zetas; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let rv32_mlkem_intt_radix16 = define
 `rv32_mlkem_intt_radix16 (c:num->int32) (f:num->int32) =
    let a0 = word_add (f 0) (f 1) and a1 = plantard (c 0) (word_sub (f 1) (f 0))
    and a2 = word_add (f 2) (f 3) and a3 = plantard (c 1) (word_sub (f 3) (f 2))
    and a4 = word_add (f 4) (f 5) and a5 = plantard (c 2) (word_sub (f 5) (f 4))
    and a6 = word_add (f 6) (f 7) and a7 = plantard (c 3) (word_sub (f 7) (f 6))
    and a8 = word_add (f 8) (f 9) and a9 = plantard (c 4) (word_sub (f 9) (f 8))
    and a10 = word_add (f 10) (f 11)
    and a11 = plantard (c 5) (word_sub (f 11) (f 10))
    and a12 = word_add (f 12) (f 13)
    and a13 = plantard (c 6) (word_sub (f 13) (f 12))
    and a14 = word_add (f 14) (f 15)
    and a15 = plantard (c 7) (word_sub (f 15) (f 14)) in
    let b0 = word_add a0 a2 and b2 = plantard (c 8) (word_sub a2 a0)
    and b1 = word_add a1 a3 and b3 = plantard (c 8) (word_sub a3 a1)
    and b4 = word_add a4 a6 and b6 = plantard (c 9) (word_sub a6 a4)
    and b5 = word_add a5 a7 and b7 = plantard (c 9) (word_sub a7 a5)
    and b8 = word_add a8 a10 and b10 = plantard (c 10) (word_sub a10 a8)
    and b9 = word_add a9 a11 and b11 = plantard (c 10) (word_sub a11 a9)
    and b12 = word_add a12 a14 and b14 = plantard (c 11) (word_sub a14 a12)
    and b13 = word_add a13 a15 and b15 = plantard (c 11) (word_sub a15 a13) in
    let d0 = word_add b0 b4 and d4 = plantard (c 12) (word_sub b4 b0)
    and d1 = word_add b1 b5 and d5 = plantard (c 12) (word_sub b5 b1)
    and d2 = word_add b2 b6 and d6 = plantard (c 12) (word_sub b6 b2)
    and d3 = word_add b3 b7 and d7 = plantard (c 12) (word_sub b7 b3)
    and d8 = word_add b8 b12 and d12 = plantard (c 13) (word_sub b12 b8)
    and d9 = word_add b9 b13 and d13 = plantard (c 13) (word_sub b13 b9)
    and d10 = word_add b10 b14 and d14 = plantard (c 13) (word_sub b14 b10)
    and d11 = word_add b11 b15 and d15 = plantard (c 13) (word_sub b15 b11) in
    [plantard (word 1290167) (word_add d0 d8);
     word_add d1 d9; word_add d2 d10; word_add d3 d11;
     word_add d4 d12; word_add d5 d13; word_add d6 d14; word_add d7 d15;
     plantard (c 14) (word_sub d8 d0); plantard (c 14) (word_sub d9 d1);
     plantard (c 14) (word_sub d10 d2); plantard (c 14) (word_sub d11 d3);
     plantard (c 14) (word_sub d12 d4); plantard (c 14) (word_sub d13 d5);
     plantard (c 14) (word_sub d14 d6); plantard (c 14) (word_sub d15 d7)]`;;

let rv32_mlkem_intt_radix8 = define
 `rv32_mlkem_intt_radix8 (c:num->int32) (f:num->int32) =
    let a0 = word_add (f 0) (f 1) and a1 = plantard (c 0) (word_sub (f 1) (f 0))
    and a2 = word_add (f 2) (f 3) and a3 = plantard (c 1) (word_sub (f 3) (f 2))
    and a4 = word_add (f 4) (f 5) and a5 = plantard (c 2) (word_sub (f 5) (f 4))
    and a6 = word_add (f 6) (f 7) and a7 = plantard (c 3) (word_sub (f 7) (f 6)) in
    let b0 = word_add a0 a2 and b2 = plantard (c 4) (word_sub a2 a0)
    and b1 = word_add a1 a3 and b3 = plantard (c 4) (word_sub a3 a1)
    and b4 = word_add a4 a6 and b6 = plantard (c 5) (word_sub a6 a4)
    and b5 = word_add a5 a7 and b7 = plantard (c 5) (word_sub a7 a5) in
    MAP (plantard (word 660565712))
     [word_add b0 b4; word_add b1 b5; word_add b2 b6; word_add b3 b7;
      plantard (c 6) (word_sub b4 b0); plantard (c 6) (word_sub b5 b1);
      plantard (c 6) (word_sub b6 b2); plantard (c 6) (word_sub b7 b3)]`;;

(* The fifteen twiddles of block b of the first loop. *)
let rv32_mlkem_intt_tw = define
 `rv32_mlkem_intt_tw b k:int32 = iword(EL (15 * b + k) rv32_mlkem_intt_zetas)`;;

let rv32_mlkem_intt_l1 = define
 `rv32_mlkem_intt_l1 (x:num->int16) b j i =
    word_zx (EL i (rv32_mlkem_intt_radix16 (rv32_mlkem_intt_tw b)
                    (\k. word_sx (x (32 * b + j + 2 * k))))):int16`;;

let rv32_mlkem_intt_l2 = define
 `rv32_mlkem_intt_l2 (y:num->int16) j r =
    word_zx (EL r (rv32_mlkem_intt_radix8
                    (\k. iword(EL (120 + k) rv32_mlkem_intt_zetas))
                    (\k. word_sx (y (j + 32 * k))))):int16`;;

(* Expand one layout value on the right of the goal. *)
let RV32_INTT_L1_EXPAND_TAC =
  REWRITE_TAC[rv32_mlkem_intt_l1; rv32_mlkem_intt_radix16] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV);;

let RV32_INTT_L2_EXPAND_TAC =
  REWRITE_TAC[rv32_mlkem_intt_l2; rv32_mlkem_intt_radix8; MAP] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[rv32_mlkem_intt_zetas] THEN CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_IWORD_CONV) THEN REWRITE_TAC[ADD_CLAUSES];;

(* Expand one layout value completely, with numeric twiddles, for the
   arithmetic proof. *)
let RV32_INTT_L1_EXPAND_CONV =
  GEN_REWRITE_CONV I [rv32_mlkem_intt_l1] THENC
  REWRITE_CONV[rv32_mlkem_intt_radix16; rv32_mlkem_intt_tw] THENC
  TOP_DEPTH_CONV let_CONV THENC ONCE_DEPTH_CONV EL_CONV THENC
  TOP_DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV THENC
  REWRITE_CONV[rv32_mlkem_intt_zetas] THENC ONCE_DEPTH_CONV EL_CONV THENC
  ONCE_DEPTH_CONV WORD_IWORD_CONV THENC REWRITE_CONV[WORD_ZX_32_16_SX];;

let RV32_INTT_L2_EXPAND_CONV =
  GEN_REWRITE_CONV I [rv32_mlkem_intt_l2] THENC
  REWRITE_CONV[rv32_mlkem_intt_radix8; MAP] THENC
  TOP_DEPTH_CONV let_CONV THENC ONCE_DEPTH_CONV EL_CONV THENC
  TOP_DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV THENC
  REWRITE_CONV[rv32_mlkem_intt_zetas] THENC ONCE_DEPTH_CONV EL_CONV THENC
  ONCE_DEPTH_CONV WORD_IWORD_CONV THENC REWRITE_CONV[WORD_ZX_32_16_SX];;

(* The second loop reads the first loop's output in its own layout. *)
let RV32_INTT_INDEX = prove
 (`!j r. j < 32 /\ r < 8
         ==> (j + 32 * r) DIV 32 = r /\ (j + 32 * r) MOD 2 = j MOD 2 /\
             ((j + 32 * r) MOD 32) DIV 2 = j DIV 2 /\
             j MOD 2 < 2 /\ j DIV 2 < 16 /\
             32 * r + j MOD 2 + 2 * (j DIV 2) = j + 32 * r`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let RV32_INTT_OUTPUT_INDEX = prove
 (`!i. i < 256
       ==> i MOD 32 < 32 /\ i DIV 32 < 8 /\ i MOD 32 + 32 * (i DIV 32) = i`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;
