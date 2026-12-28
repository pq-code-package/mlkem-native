(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The rounded division in the AArch64 compression code.                     *)
(* ========================================================================= *)

needs "mlkem_native/common/rounded_division.ml";;

(* ------------------------------------------------------------------------- *)
(* The code compresses x < 3329 with one SQDMULH or SQRDMULH, that is, by    *)
(* the saturated value of (2 * x * m + n) div 2^k. For these x, all values   *)
(* are nonnegative and nothing saturates. The tactic turns a goal            *)
(*                                                                           *)
(*   word_subword (code x) (0,d) = compress_d x                              *)
(*                                                                           *)
(* into one about natural numbers. `quotient` is the value that the code     *)
(* computes, as a term (m * val x + n) DIV 2^k, and `bound` its maximum.     *)
(* ------------------------------------------------------------------------- *)

let COMPRESS_SQDMULH_TAC defs quotient bound =
  REPEAT STRIP_TAC THEN REWRITE_TAC defs THEN
  SUBGOAL_THEN
   `ival(x:int16) = &(val x) /\
    ival(word_join (word 0:int16) x:int32) = &(val x)`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IVAL_EQ_VAL;
      W(MP_TAC o PART_MATCH (lhand o rand) IVAL_EQ_VAL o lhand o snd) THEN
      REWRITE_TAC[VAL_WORD_JOIN; VAL_WORD_0]] THEN
    WORD_SIZE_REDUCE_TAC THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `x < 3329 ==> x < 4294967296`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_DIV] THEN
  W(fun (_,w) ->
    let tm = find_term
     (can (term_match [] `iword_saturate(&n:int):N word`)) w in
    MP_TAC(PART_MATCH (lhand o rand) IWORD_SATURATE_SMALL tm)) THEN
  WORD_SIZE_REDUCE_TAC THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD; VAL_WORD_ADD] THEN
  WORD_SIZE_REDUCE_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 * x * n = (2 * n) * x`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  COMPRESS_QUOTIENT_TAC quotient bound;;
