(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof that the two RV32 loops compute the inverse ML-KEM NTT.            *)
(* ========================================================================= *)

(* `RV32_MLKEM_INTT_LAYOUT_CORRECT` proves, for every output coefficient of
   the two layouts in `mlkem_intt_layout.ml`, that it is congruent to
   `inverse_ntt` and bounded by 1664, for any 16-bit inputs. It reasons only
   about words, not about registers or memory.

   Each output is expanded into its butterfly network and the congruence and
   bound are propagated with `ASM_CONGBOUND_RULE`. The results for all
   subterms are cached, so every butterfly is analysed once even though the
   outputs of one loop iteration share most of their network. *)

needs "mlkem_native/riscv32/proofs/mlkem_intt_layout.ml";;

let RV32_INTT_MEMO_CONGBOUND lfn0 =
  let memo = ref lfn0 in
  let rec cb tm =
    try apply !memo tm with Failure _ ->
    let th =
      match tm with
        Comb(Comb(Const("plantard",_),_),a) ->
          ignore(cb a); PLANTARD_CONGBOUND_RULE !memo tm
      | Comb(Comb(Const(("word_add"|"word_sub"),_),l),r) ->
          ignore(cb l); ignore(cb r); ASM_CONGBOUND_RULE !memo tm
      | Comb(Const("word_sx",_),t) ->
          ignore(cb t); ASM_CONGBOUND_RULE !memo tm
      | _ ->
          let f = fst(strip_comb tm) in
          let name = if is_const f then fst(dest_const f) else "" in
          if name = "rv32_mlkem_intt_l1" || name = "rv32_mlkem_intt_l2" then
            let eth = if name = "rv32_mlkem_intt_l1"
                      then RV32_INTT_L1_EXPAND_CONV tm
                      else RV32_INTT_L2_EXPAND_CONV tm in
            SUBS[SYM eth] (cb(rand(concl eth)))
          else ASM_CONGBOUND_RULE !memo tm in
    memo := (tm |-> th) !memo; th in
  cb;;

let RV32_MLKEM_INTT_LAYOUT_CORRECT = prove
 (`!x:num->int16. !j r. j < 32 /\ r < 8
     ==> (ival(rv32_mlkem_intt_l2
                (\n. rv32_mlkem_intt_l1 x (n DIV 32) (n MOD 2) ((n MOD 32) DIV 2))
                j r) ==
          inverse_ntt (ival o x) (j + 32 * r)) (mod &3329) /\
         abs(ival(rv32_mlkem_intt_l2
                (\n. rv32_mlkem_intt_l1 x (n DIV 32) (n MOD 2) ((n MOD 32) DIV 2))
                j r)) <= &1664`,
  GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  let cb = RV32_INTT_MEMO_CONGBOUND undefined in
  REPEAT CONJ_TAC THEN
  W(fun (_,w) ->
    let t = rand(find_term (fun u -> is_comb u && is_const(rator u) &&
                                 fst(dest_const(rator u)) = "ival") w) in
    if can (term_match [] `abs(x:int) <= b`) w then
      MP_TAC(CONJUNCT2(cb t)) THEN REWRITE_TAC[INT_ABS_BOUNDS] THEN
      INT_ARITH_TAC
    else
      MP_TAC(CONJUNCT1(cb t)) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] INT_CONG_TRANS) THEN
      CONV_TAC(ONCE_DEPTH_CONV INVERSE_NTT_CONV) THEN
      REWRITE_TAC[GSYM INT_REM_EQ; o_THM] THEN CONV_TAC INT_REM_DOWN_CONV THEN
      REWRITE_TAC[INT_REM_EQ] THEN
      REWRITE_TAC[REAL_INT_CONGRUENCE; INT_OF_NUM_EQ; ARITH_EQ] THEN
      REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      POP_ASSUM_LIST(K REAL_INTEGER_TAC)));;
