(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Safety of programs with loops.                                            *)
(*                                                                           *)
(* PROVE_SAFETY_SPEC_TAC simulates every iteration of a loop.                *)
(* PROVE_LOOP_SAFETY_TAC uses loop invariants instead, so it simulates each  *)
(* loop once.                                                                *)
(*                                                                           *)
(* Load this file after s2n-bignum's arm or x86 base.ml and consttime.ml.    *)
(* ========================================================================= *)

(* Prove `!i. i < k ==> P i`, for the i in the goal, by computing each case. *)
let LOOP_INDEX_CASES_TAC i:tactic =
  let bound = `i:num < k` in
  fun (asl,w) ->
    let th = tryfind (fun (_,th) ->
      let l,_ = dest_binary "<" (concl th) in
      if l = i && can (term_match [] bound) (concl th) then th else fail())
      asl in
    (MP_TAC th THEN POP_ASSUM_LIST(K ALL_TAC) THEN SPEC_TAC(i,i) THEN
     CONV_TAC EXPAND_CASES_CONV THEN
     CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC INT_RED_CONV ORELSEC
                         WORD_RED_CONV)) THEN
     REWRITE_TAC[]) (asl,w);;

(* Simulate n instructions with `step_tac`. The contents of vector registers *)
(* don't matter for safety, so drop them.                                    *)
let SAFE_SIM_TAC (step_tac:int list->tactic) n =
  let is_vector th =
    let l,r = dest_eq(concl th) in
    name_of(fst(strip_comb l)) = "read" && mem (type_of r)
      [`:int128`; `:int256`; `:int512`] in
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ENSURES_INIT_TAC "s0" THEN TRY STRIP_EXISTS_ASSUM_TAC THEN
  MAP_EVERY (fun k ->
    step_tac [k] THEN DISCARD_ASSUMPTIONS_TAC (fun th ->
      try is_vector th with Failure _ -> false)) (1--n) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN
  (* Later steps simplify events that are already there in the same way. *)
  CONV_TAC(DEPTH_CONV WORD_RED_CONV);;

(* ------------------------------------------------------------------------- *)
(*   PROVE_LOOP_SAFETY_TAC step_tac [loop_1; ..; loop_m] n                   *)
(*                                                                           *)
(* proves a safety theorem as mk_safety_spec states it, for a program with   *)
(* m loops, one after the other. Each loop is (n0,k,pc1,pc2,inv,n1):         *)
(*                                                                           *)
(*   n0 instructions lead to pc1, the start of the loop,                     *)
(*   k iterations of n1 instructions follow, each from pc1; the last one     *)
(*   ends at pc2 instead of pc1.                                             *)
(*                                                                           *)
(* After the last loop, the program runs n instructions to its end.          *)
(*                                                                           *)
(* `inv` is the invariant \i s. ..: the registers and the memory that        *)
(* determine addresses and branches after i iterations. `step_tac` is        *)
(* ARM_STEPS_TAC exec or X86_STEPS_TAC exec. The events are                  *)
(*                                                                           *)
(*   APPEND f_after_1 (APPEND (ENUMERATEL k_1 f_loop_1) f_start)             *)
(*                                                                           *)
(* for one loop, in reverse order like all events. For more loops, this list *)
(* takes the place of f_start.                                               *)
(* ------------------------------------------------------------------------- *)

let PROVE_LOOP_SAFETY_TAC (step_tac:int list->tactic) loops n:tactic =
  let rec dest_funs ty = match ty with
      Tyapp("fun",[a;b]) -> let l,r = dest_funs b in a::l,r
    | _ -> [],ty in
  let concrete_f_events f =
    let tys,evs = dest_funs (type_of f) in
    let args = map (fun (ty,k) -> mk_var("a" ^ string_of_int k,ty))
                   (zip tys (1--length tys)) in
    let events name ty =
      list_mk_comb(mk_var("f_ev_" ^ name,itlist mk_fun_ty tys ty),args) in
    let add_loop before (j,(_,k,_,_,_,_)) =
      let j = string_of_int j in
      list_mk_icomb "APPEND"
       [events ("after_" ^ j) evs;
        list_mk_icomb "APPEND"
         [list_mk_icomb "ENUMERATEL"
           [k; events ("loop_" ^ j) (mk_fun_ty `:num` evs)];
          before]] in
    list_mk_abs(args,rev_itlist (C add_loop) (zip (1--length loops) loops)
                                (events "start" evs)) in
  (* The rest of the invariant, for the counters i, then the events *)
  let finish_tac index_tac =
    REPEAT(CONJ_TAC THENL
     [FIRST [REFL_TAC; CONV_TAC WORD_RULE; index_tac]; ALL_TAC]) THEN
    DISCHARGE_SAFETY_PROPERTY_TAC in
  (* To the start of the next loop, with counter 0, or to the end *)
  let straight_tac n =
    SAFE_SIM_TAC step_tac n THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; SUB_0] THEN
    finish_tac (CONV_TAC WORD_REDUCE_CONV) in
  (* From the last loop to the first, so each call meets one loop less *)
  let rec loops_tac loops n = match loops with
      [] -> straight_tac n
    | (n0,k,pc1,pc2,inv,n1)::before ->
        let i = fst(dest_abs inv) in
        ENSURES_EVENTS_WHILE_UP2_TAC k pc1 pc2 inv THEN
        REPEAT CONJ_TAC THENL
         [CONV_TAC NUM_REDUCE_CONV;
          REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN loops_tac before n0;
          X_GEN_TAC i THEN STRIP_TAC THEN SAFE_SIM_TAC step_tac n1 THEN
          finish_tac (LOOP_INDEX_CASES_TAC i);
          straight_tac n] in
  W(fun (asl,w) ->
    CONCRETIZE_F_EVENTS_TAC(concrete_f_events(fst(dest_exists w)))) THEN
  REPEAT META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              SOME_FLAGS; ALL; ALLPAIRS; PAIRWISE;
              NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  loops_tac (rev loops) n;;

(* ------------------------------------------------------------------------- *)
(* Safety theorems of subroutines often don't mention the frame. But the     *)
(* tactics for saving and restoring registers need it. Prove the goal with   *)
(* the frame of the correctness theorem `correct_th` instead.                *)
(* ------------------------------------------------------------------------- *)

let EVENTUALLY_WEAKEN = prove
 (`!step P Q (s:S). (!s. P s ==> Q s)
                    ==> eventually step P s ==> eventually step Q s`,
  MESON_TAC[EVENTUALLY_MONO]);;

let ENSURES_ANY_FRAME = prove
 (`!step P Q (R:S->S->bool).
        ensures step P Q R ==> ensures step P Q (\s s'. T)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC EVENTUALLY_WEAKEN THEN SIMP_TAC[]);;

let SAFE_WITH_FRAME_TAC correct_th:tactic =
  let dest_triple tm =
    let vs,bod = strip_forall tm in
    let hyp,ens = dest_imp bod in vs,hyp,rator ens,rand ens in
  fun (asl,w) ->
    let f,bod = dest_exists w in
    let vs,hyp,ens,_ = dest_triple bod
    and _,_,_,frame = dest_triple (concl correct_th) in
    let w' = mk_exists(f,list_mk_forall(vs,mk_imp(hyp,mk_comb(ens,frame)))) in
    (SUBGOAL_THEN w' (X_CHOOSE_THEN f (fun th ->
       EXISTS_TAC f THEN MAP_EVERY (fun v -> X_GEN_TAC v) vs THEN
       DISCH_THEN(fun h -> MATCH_ACCEPT_TAC
         (MATCH_MP ENSURES_ANY_FRAME (MP (SPECL vs th) h))))))
    (asl,w);;
