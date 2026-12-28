(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Rounded divisions computed in two ways.                                   *)
(*                                                                           *)
(* Compression divides by 3329, but the code multiplies by a constant and    *)
(* shifts:                                                                   *)
(*                                                                           *)
(*     (m * x + n) DIV d = (a * x + b) DIV p     for all x < p.              *)
(*                                                                           *)
(* The tactic below proves this from a bound on the error of the constant m, *)
(* without looking at every x.                                               *)
(* ========================================================================= *)

needs "Library/words.ml";;

(* If a has an inverse u modulo p, only one x < p gives the remainder r.     *)

let SAME_REMAINDER = prove
 (`!a b p u v x y q r s.
        a * u = p * v + 1 /\
        a * x + b = q * p + r /\ a * y + b = s * p + r /\
        x < p /\ y < p
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x == y) (mod p)` MP_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC NUMBER_RULE;
    ASM_SIMP_TAC[CONG; MOD_LT]]);;

(* ------------------------------------------------------------------------- *)
(* ROUNDED_DIV_TAC solves goals of the form above for numerals m, n, d, a,   *)
(* b, p, given the assumption x < p. Write a * x + b = q * p + r with r < p. *)
(* The left side is q as long as the error of m / d against a / p does not   *)
(* reach the next multiple of d. Linear arithmetic shows this for all r but  *)
(* the last few, and each of these belongs to a single x, which we evaluate. *)
(* ------------------------------------------------------------------------- *)

let ROUNDED_DIV_TAC (asl,w as gl) =
  let dest_mul tm = (* constant and variable of c * x or x * c *)
    let y,z = dest_binop `( * ):num->num->num` tm in
    if is_numeral y then y,z else z,y
  and dest_add = dest_binop `(+):num->num->num`
  and dest_div = dest_binop `(DIV)` in
  let l,r = dest_eq w in
  let nd,dtm = dest_div l and ab,ptm = dest_div r in
  let mx,ntm = dest_add nd and ax,btm = dest_add ab in
  let mtm,x = dest_mul mx and atm,_ = dest_mul ax in
  let m = dest_numeral mtm and n = dest_numeral ntm
  and d = dest_numeral dtm and a = dest_numeral atm
  and b = dest_numeral btm and p = dest_numeral ptm in
  let below_p = map num (0 -- (Num.int_of_num p - 1)) in
  (* p * (m * x + n) = d * p * q + d * r + error, error = slope * x + const *)
  let slope = p */ m -/ a */ d and const = p */ n -/ b */ d in
  let max_error = max_num const (const +/ slope */ (p -/ num 1)) in
  let exceptions = filter (fun r -> d */ r +/ max_error >=/ d */ p) below_p in
  let q = genvar `:num` and rem = genvar `:num` in
  (* The remainder r belongs to the single input y. *)
  let EXCEPTION_TAC r =
    let y = find (fun y -> mod_num (a */ y +/ b) p =/ r) below_p
    and u = find (fun u -> mod_num (a */ u) p =/ num 1) below_p in
    let th = SPECL
     [atm; btm; ptm; mk_numeral u; mk_numeral(quo_num (a */ u) p);
      x; mk_numeral y; q; mk_numeral r; mk_numeral(quo_num (a */ y +/ b) p)]
     SAME_REMAINDER in
    SUBGOAL_THEN (mk_eq(x,mk_numeral y)) SUBST_ALL_TAC THENL
     [MATCH_MP_TAC th THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC] in
  (MP_TAC(SPECL [ab; ptm] DIVISION) THEN
   ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
   SPEC_TAC(r,q) THEN SPEC_TAC(mk_binop `(MOD)` ab ptm,rem) THEN
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   MAP_EVERY
    (fun r -> ASM_CASES_TAC (mk_eq(rem,mk_numeral r)) THENL
      [POP_ASSUM SUBST_ALL_TAC THEN EXCEPTION_TAC r; ALL_TAC])
    exceptions THEN
   MATCH_MP_TAC DIV_UNIQ THEN
   EXISTS_TAC (mk_binop `(-):num->num->num` nd
                 (mk_binop `( * ):num->num->num` q dtm)) THEN
   ASM_ARITH_TAC) gl;;

(* Replace the division by 3329 on the right side of the goal by the term t, *)
(* and add t <= bound as an antecedent.                                      *)

let COMPRESS_QUOTIENT_TAC t bound =
  W(fun (_,w) ->
    let quotient = find_term
     (fun u -> is_binop `(DIV)` u && rand u = `3329`) (rand w) in
    SUBGOAL_THEN (mk_eq(t,quotient)) (SUBST1_TAC o SYM) THENL
     [ROUNDED_DIV_TAC; ALL_TAC]) THEN
  SUBGOAL_THEN (mk_binop `(<=):num->num->bool` t bound) MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Values of word operations, with the word sizes evaluated.                 *)
(* ------------------------------------------------------------------------- *)

let WORD_SIZE_REDUCE_TAC =
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV;;

let IWORD_SATURATE_SMALL = prove
 (`!n. n < 2 EXP (dimindex(:N) - 1)
       ==> iword_saturate(&n:int):N word = word n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[iword_saturate; IVAL_WORD_INT_MIN; IVAL_WORD_INT_MAX] THEN
  REWRITE_TAC[WORD_IWORD] THEN
  FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  MP_TAC(SPEC `n:num` INT_POS) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN INT_ARITH_TAC);;

let WORD_SX_SMALL = prove
 (`!x:M word. val x < 2 EXP (dimindex(:M) - 1)
              ==> word_sx x:N word = word(val x)`,
  SIMP_TAC[word_sx; IVAL_EQ_VAL; WORD_IWORD]);;
