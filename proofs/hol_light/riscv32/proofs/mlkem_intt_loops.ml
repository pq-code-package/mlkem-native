(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Loop theorems of the RV32 ML-KEM inverse NTT.                            *)
(* ========================================================================= *)

(* This file states and proves the section theorems of the inverse NTT from a
   description of the routine (`rv32_intt_profile`):

   - `..._setup`: set up the constants and pointers of the first loop.
   - First loop, layers 7-4: `..._pass1_group` for the sixteen coefficients
     with one offset j in one block, with its twiddles read from the zeta
     table in `..._pass1_groupw`; `..._pass1_tail` advances the pointers;
     `..._pass1_body` joins two groups and the tail, and `..._pass1_loop`
     runs the eight blocks. `..._pass1_exit` also loads the twiddles of
     the second loop into S0-S6.
   - Second loop, layers 3-1 and the scaling: `..._pass2_body` for one
     offset j, then `..._pass2_backedge`, `..._pass2_exit` and
     `..._pass2_loop`.
   - `..._core`: the complete transform, using
     `RV32_MLKEM_INTT_LAYOUT_CORRECT`.

   Every body is simulated once with a symbolic iteration index, so the
   proof never unrolls a loop. *)

needs "mlkem_native/riscv32/proofs/mlkem_intt_arithmetic.ml";;

type rv32_intt_profile =
  { mc : string;                        (* name of the code constant *)
    exec : thm * thm option array;      (* its execution theorem *)
    p1_head : int;                      (* offset of the first loop *)
    g_steps : int;                      (* instructions of a group *)
    p2_steps : int };;                  (* instructions of a second body *)

let rv32_i1_group1 p = p.p1_head + 4 * p.g_steps;;
let rv32_i1_tail p = rv32_i1_group1 p + 4 * p.g_steps;;
let rv32_i1_branch p = rv32_i1_tail p + 8;;
let rv32_i2_head p = rv32_i1_branch p + 48;;
let rv32_i2_branch p = rv32_i2_head p + 4 * p.p2_steps;;
let rv32_intt_core_end p = rv32_i2_branch p + 4;;

let rv32_it0 = "read T0 s = word 218169344 /\\ ";;

let rv32_intt_table = `rv32_mlkem_intt_zetas`;;

let RV32_MLKEM_INTT_TABLE_READ =
  GEN `zetas:int32`
   (REWRITE_RULE[RV32_MLKEM_INTT_ZETAS_LENGTH]
     (SPECL [`zetas:int32`; rv32_intt_table] RV32_WORDLIST_TABLE_READ));;

let RV32_MLKEM_INTT_TABLE_INTRO =
  GEN `zetas:int32`
   (REWRITE_RULE[RV32_MLKEM_INTT_ZETAS_LENGTH]
     (SPECL [`zetas:int32`; rv32_intt_table] RV32_WORDLIST_TABLE_INTRO));;

let rv32_intt_w =
  "wordlist_from_memory(zetas,127) s:int32 list = MAP iword rv32_mlkem_intt_zetas";;

let rv32_isec_goal ?(paren=false) vars hyps mc pcs pre pce post frame =
  let wrap pc body =
    let a = Printf.sprintf
      "aligned_bytes_loaded s (word pc) %s /\\ read PC s = word(pc + %d) /\\ %s"
      mc pc body in
    if paren then Printf.sprintf "(%s) /\\ %s" a rv32_intt_w else a in
  parse_term(Printf.sprintf "!%s. %s ensures riscv (\\s. %s) (\\s. %s) (%s)"
    vars (if hyps = "" then "" else hyps ^ " ==>")
    (wrap pcs pre) (wrap pce post) frame);;

(* ------------------------------------------------------------------------- *)
(* First loop.                                                               *)
(* ------------------------------------------------------------------------- *)

let rv32_i1_inv cond = Printf.sprintf
  "(!c k q. c < 8 /\\ k < 2 /\\ q < 16
      ==> read (memory :> bytes16 (word_add a (word(2 * (32 * c + k + 2 * q))))) s =
          if %s then rv32_mlkem_intt_l1 x c k q else x (32 * c + k + 2 * q))" cond;;

let rv32_i1_invall =
  "(!c k q. c < 8 /\\ k < 2 /\\ q < 16
      ==> read (memory :> bytes16 (word_add a (word(2 * (32 * c + k + 2 * q))))) s =
          rv32_mlkem_intt_l1 x c k q)";;

let rv32_i1_frame =
  "MAYCHANGE [PC; T1; T3; T4; A1; A2; A3; A4; A5; A6; A7;
              S0; S1; S2; S3; S4; S5; S6; S7; S8; S9; S10; S11] ,,
   MAYCHANGE [memory :> bytes(a,512)] ,, MAYCHANGE [events]";;

let rv32_i1_regs_z p = Printf.sprintf
  "%sread T2 s = word 1290167 /\\ read A0 s = a /\\ read A1 s = z /\\
   read T4 s = word_add a (word(64 * b)) /\\ read T3 s = word_add a (word 512)"
  rv32_it0;;

let rv32_i1_regs p b = Printf.sprintf
  "%sread T2 s = word 1290167 /\\ read A0 s = a /\\
   read A1 s = word_add zetas (word(60 * %s)) /\\
   read T4 s = word_add a (word(64 * %s)) /\\ read T3 s = word_add a (word 512)"
  rv32_it0 b b;;

let rv32_i1_vars = "a zetas:int32. !x:num->int16. !b pc";;

let rv32_i1_hyps p = Printf.sprintf
  "aligned 2 a /\\ aligned 4 zetas /\\
   nonoverlapping ((word pc):int32,LENGTH %s) (a,512) /\\
   nonoverlapping (a,512) (zetas,508)" p.mc;;

let rv32_ijcond jj = Printf.sprintf "c < b \\/ c = b /\\ k < %d" jj;;

(* The group of offset jj, with the fifteen twiddles at z given directly. *)
let rv32_intt_pass1_group_goal p jj =
  let pcs = if jj = 0 then p.p1_head else rv32_i1_group1 p in
  rv32_isec_goal "a z:int32. !x:num->int16. !b pc"
    (Printf.sprintf "aligned 2 a /\\ aligned 4 z /\\ b < 8 /\\
                     nonoverlapping ((word pc):int32,LENGTH %s) (a,512)" p.mc)
    p.mc pcs
    (rv32_i1_regs_z p ^ " /\\
     (!k. k < 15 ==> read (memory :> bytes32 (word_add z (word(4 * k)))) s =
                     rv32_mlkem_intt_tw b k) /\\ " ^ rv32_i1_inv (rv32_ijcond jj))
    (pcs + 4 * p.g_steps)
    (rv32_i1_regs_z p ^ " /\\ " ^ rv32_i1_inv (rv32_ijcond (jj + 1)))
    "MAYCHANGE [PC; T1; A2; A3; A4; A5; A6; A7;
                S0; S1; S2; S3; S4; S5; S6; S7; S8; S9; S10; S11] ,,
     MAYCHANGE [memory :> bytes(a,512)] ,, MAYCHANGE [events]";;

let RV32_INTT_PASS1_ORTHOGONAL_FACTS_TAC jj =
  MAP_EVERY (fun q ->
    MP_TAC(SPECL [`a:int32`; `c:num`; `k:num`; `q:num`; `b:num`;
                  mk_small_numeral jj; mk_small_numeral q]
                 RV32_NTT_PASS2_COEFFICIENT_ORTHOGONAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN(ASSUME_TAC o CONV_RULE(RAND_CONV
        (DEPTH_CONV NUM_RED_CONV THENC ONCE_DEPTH_CONV RV32_NTT_PASS2_ADDR_CONV)))])
   (0--15);;

let rv32_intt_pass1_group_tac p jj =
  let n = p.g_steps in
  let nload = n - 16 in
  let sfin = mk_var("s" ^ string_of_int n,`:riscvstate`) in
  let jt = mk_small_numeral jj and jt1 = mk_small_numeral (jj + 1) in
  MAP_EVERY X_GEN_TAC [`a:int32`; `z:int32`; `x:num->int16`; `b:num`; `pc:num`] THEN
  REWRITE_TAC[fst p.exec] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `aligned 2 (word_add a (word(64 * b)):int32)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALIGNED_WORD_ADD_EQ; ALIGNED_WORD; DIMINDEX_32] THEN
    CONJ_TAC THENL
     [CONV_TAC NUM_DIVIDES_CONV;
      MATCH_MP_TAC DIVIDES_RMUL THEN CONV_TAC NUM_DIVIDES_CONV];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) && length(fst(strip_forall(concl th))) = 3
    then LABEL_TAC "memory_invariant" th else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) && length(fst(strip_forall(concl th))) = 1
    then LABEL_TAC "twiddles" th else NO_TAC) THEN
  MAP_EVERY (fun q -> USE_THEN "memory_invariant" (fun th ->
     ASSUME_TAC
      (CONV_RULE(DEPTH_CONV NUM_RED_CONV THENC
                 ONCE_DEPTH_CONV RV32_NTT_PASS2_ADDR_CONV)
        (REWRITE_RULE[LT_REFL]
          (MP (SPECL [`b:num`; jt; mk_small_numeral q] th)
              (CONJ (ASSUME `b < 8`)
                 (CONJ (rv32_lt_th jj 2) (rv32_lt_th q 16)))))))) (0--15) THEN
  MAP_EVERY (fun k -> USE_THEN "twiddles" (fun th ->
     ASSUME_TAC
      (REWRITE_RULE[WORD_ADD_0]
        (CONV_RULE(RATOR_CONV(DEPTH_CONV NUM_RED_CONV))
          (MP (SPEC (mk_small_numeral k) th) (rv32_lt_th k 15)))))) (0--14) THEN
  RISCV_STEPS_TAC p.exec (1--nload) THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
       vfree_in (mk_var("s" ^ string_of_int nload,`:riscvstate`)) (concl th)
    then LABEL_TAC "prestore_memory" th else NO_TAC) THEN
  MAP_EVERY (fun k ->
    RISCV_STEP_TAC p.exec [] ("s" ^ string_of_int k) None
     (fun th -> LABEL_TAC ("store" ^ string_of_int (k - nload - 1)) th THEN STRIP_TAC))
   ((nload+1)--n) THEN
  SUBGOAL_THEN
   (subst [sfin,`s:riscvstate`; jt1,`J:num`]
     `!c k q. c < 8 /\ k < 2 /\ q < 16
         ==> read (memory :> bytes16 (word_add a (word(2 * (32 * c + k + 2 * q))))) s =
             if c < b \/ c = b /\ k < J then rv32_mlkem_intt_l1 x c k q
             else x (32 * c + k + 2 * q)`)
  ASSUME_TAC THENL
   [RV32_NTT_STORED_CONTEXT_TAC sfin [`b < 8`] THEN
    MAP_EVERY X_GEN_TAC [`c:num`; `k:num`; `q:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC (subst [jt,`J:num`] `c:num = b /\ k:num = J`) THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      REWRITE_TAC[LT_REFL; rv32_lt_th jj (jj+1)] THEN
      SUBGOAL_THEN
       `q = 0 \/ q = 1 \/ q = 2 \/ q = 3 \/ q = 4 \/ q = 5 \/ q = 6 \/ q = 7 \/
        q = 8 \/ q = 9 \/ q = 10 \/ q = 11 \/ q = 12 \/ q = 13 \/ q = 14 \/ q = 15`
      MP_TAC THENL [UNDISCH_TAC `q < 16` THEN ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
      CONV_TAC(DEPTH_CONV NUM_RED_CONV THENC
               ONCE_DEPTH_CONV RV32_NTT_PASS2_ADDR_CONV) THEN
      RV32_NTT_STORED_VALUE_TAC THEN RV32_PLANTARD_FOLD_TAC THEN
      RV32_INTT_L1_EXPAND_TAC;
      SUBGOAL_THEN
       (subst [jt,`J:num`; jt1,`J1:num`]
         `(c < b \/ c = b /\ k < J1) <=> (c < b \/ c = b /\ k < J)`)
      SUBST1_TAC THENL
       [UNDISCH_TAC (subst [jt,`J:num`] `~(c:num = b /\ k:num = J)`) THEN
        ARITH_TAC; ALL_TAC] THEN
      RV32_INTT_PASS1_ORTHOGONAL_FACTS_TAC jj THEN
      RV32_NTT_UNCHANGED_CHAIN_TAC 16 nload];
    ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC ("s" ^ string_of_int n) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* The same group with its twiddles read from the table. *)
let rv32_intt_pass1_groupw_goal p jj =
  let pcs = if jj = 0 then p.p1_head else rv32_i1_group1 p in
  rv32_isec_goal ~paren:true rv32_i1_vars ("b < 8 /\\ " ^ rv32_i1_hyps p) p.mc pcs
    (rv32_i1_regs p "b" ^ " /\\ " ^ rv32_i1_inv (rv32_ijcond jj))
    (pcs + 4 * p.g_steps)
    (rv32_i1_regs p "b" ^ " /\\ " ^ rv32_i1_inv (rv32_ijcond (jj + 1)))
    rv32_i1_frame;;

let rv32_intt_pass1_groupw_tac group =
  MAP_EVERY X_GEN_TAC [`a:int32`; `zetas:int32`; `x:num->int16`; `b:num`; `pc:num`] THEN
  STRIP_TAC THEN
  let gth = SPECL [`a:int32`; `word_add zetas (word(60 * b)):int32`;
                   `x:num->int16`; `b:num`; `pc:num`] group in
  let ens = rv32_ens gth in
  let s,pbody = dest_abs(rand(rator(rator ens))) and frm = rand ens in
  let pre' = mk_abs(s, mk_conj(pbody, rv32_table_term rv32_intt_table s)) in
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frm THEN
  CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC pre' THEN CONJ_TAC THENL
   [X_GEN_TAC `s:riscvstate` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `word_add (word_add zetas (word (60 * b))) (word (4 * k)):int32 =
      word_add zetas (word(4 * (15 * b + k)))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[rv32_mlkem_intt_tw] THEN
    MATCH_MP_TAC RV32_MLKEM_INTT_TABLE_READ THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    RV32_MLKEM_TABLE_INVARIANT_TAC THEN MATCH_MP_TAC gth THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ALIGNED_WORD_ADD_EQ; ALIGNED_WORD; DIMINDEX_32] THEN
    CONJ_TAC THENL
     [CONV_TAC NUM_DIVIDES_CONV;
      REWRITE_TAC[ARITH_RULE `60 * b = 4 * (15 * b)`] THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]]];;

let rv32_intt_pass1_tail_goal p =
  rv32_isec_goal ~paren:true rv32_i1_vars ("b < 8 /\\ " ^ rv32_i1_hyps p) p.mc
    (rv32_i1_tail p)
    (rv32_i1_regs p "b" ^ " /\\ " ^ rv32_i1_inv (rv32_ijcond 2))
    (rv32_i1_branch p)
    (rv32_i1_regs p "(b + 1)" ^ " /\\ " ^ rv32_i1_inv "c < b + 1")
    rv32_i1_frame;;

let rv32_intt_pass1_tail_tac p =
  MAP_EVERY X_GEN_TAC [`a:int32`; `zetas:int32`; `x:num->int16`; `b:num`; `pc:num`] THEN
  STRIP_TAC THEN RV32_MLKEM_TABLE_INVARIANT_TAC THEN
  REWRITE_TAC[fst p.exec] THEN
  ENSURES_INIT_TAC "s0" THEN
  RISCV_STEPS_TAC p.exec (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE RV32_INV_TAC ORELSE RV32_WORD_ADDR_TAC);;

let rv32_intt_pass1_backedge_goal p =
  rv32_isec_goal ~paren:true rv32_i1_vars ("0 < b /\\ b < 8 /\\ " ^ rv32_i1_hyps p)
    p.mc (rv32_i1_branch p)
    (rv32_i1_regs p "b" ^ " /\\ " ^ rv32_i1_inv "c < b")
    p.p1_head
    (rv32_i1_regs p "b" ^ " /\\ " ^ rv32_i1_inv "c < b")
    rv32_i1_frame;;

let rv32_intt_pass1_backedge_tac p =
  MAP_EVERY X_GEN_TAC [`a:int32`; `zetas:int32`; `x:num->int16`; `b:num`; `pc:num`] THEN
  STRIP_TAC THEN RV32_MLKEM_TABLE_INVARIANT_TAC THEN
  REWRITE_TAC[fst p.exec] THEN
  SUBGOAL_THEN `~(word_add a (word(64 * b)):int32 = word_add a (word 512))`
  ASSUME_TAC THENL
   [REWRITE_TAC[WORD_RULE
      `word_add a (word x):int32 = word_add a (word y) <=> (word x:int32) = word y`;
      WORD_EQ; DIMINDEX_32; CONG] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `64 * b < 4294967296` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[MOD_LT] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  RISCV_STEPS_TAC p.exec [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* Registers of the second loop at offset i. *)
let rv32_i2_regs p t4 = Printf.sprintf
  "%sread S0 s = word 1094061961 /\\ read S1 s = word 2447447570 /\\
   read S2 s = word 812805466 /\\ read S3 s = word 3408622288 /\\
   read S4 s = word 4243360600 /\\ read S5 s = word 3328631909 /\\
   read S6 s = word 2230699446 /\\ read S7 s = word 660565712 /\\
   read A0 s = a /\\ read T4 s = %s /\\ read T3 s = word_add a (word 64)"
  rv32_it0 t4;;

(* The loop exit after the last block, with the loads of the second loop's
   twiddles and constants. *)
let rv32_intt_pass1_exit_goal p =
  rv32_isec_goal ~paren:true rv32_i1_vars ("b = 8 /\\ " ^ rv32_i1_hyps p)
    p.mc (rv32_i1_branch p)
    (rv32_i1_regs p "b" ^ " /\\ " ^ rv32_i1_inv "c < b")
    (rv32_i2_head p) (rv32_i2_regs p "a" ^ " /\\ " ^ rv32_i1_invall)
    rv32_i1_frame;;

(* The seven table reads of the twiddles of the second loop at state s,
   from the table assertion `wth`. *)
let rv32_intt_p2_read_ths s wth =
  map (fun i ->
    CONV_RULE(DEPTH_CONV NUM_RED_CONV THENC
              REWRITE_CONV[rv32_mlkem_intt_zetas] THENC
              ONCE_DEPTH_CONV EL_CONV THENC ONCE_DEPTH_CONV WORD_IWORD_CONV)
     (MP (SPECL [`zetas:int32`; s; mk_small_numeral (120 + i)]
            RV32_MLKEM_INTT_TABLE_READ)
         (CONJ wth (rv32_lt_th (120 + i) 127)))) (0--6);;

let rv32_intt_pass1_exit_tac p =
  MAP_EVERY X_GEN_TAC [`a:int32`; `zetas:int32`; `x:num->int16`; `b:num`; `pc:num`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  W(fun (_,w) ->
    let s,pb = dest_abs(rand(rator(rator w))) in
    let a,wt = dest_conj pb in
    let ths = rv32_intt_p2_read_ths s (ASSUME wt) in
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC (mk_abs(s, mk_conj(list_mk_conj(conjuncts a @ map concl ths), wt))) THEN
    CONJ_TAC THENL
     [X_GEN_TAC s THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST(map (fun th -> FIRST_ASSUM(fun h -> ACCEPT_TAC(PROVE_HYP h th))) ths);
      ALL_TAC]) THEN
  RV32_MLKEM_TABLE_INVARIANT_TAC THEN
  REWRITE_TAC[fst p.exec] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_RED_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  RISCV_STEPS_TAC p.exec (1--12) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE RV32_INV_TAC);;

let rv32_ip1_mid p cond =
  parse_term("\\s:riscvstate. " ^ rv32_i1_regs p "b" ^ " /\\ " ^ rv32_i1_inv cond ^
             " /\\ " ^ rv32_intt_w);;

let rv32_intt_pass1_body_goal p =
  rv32_isec_goal rv32_i1_vars ("b < 8 /\\ " ^ rv32_i1_hyps p) p.mc
    p.p1_head
    (rv32_i1_regs p "b" ^ " /\\ " ^ rv32_i1_inv "c < b" ^ " /\\ " ^ rv32_intt_w)
    (rv32_i1_branch p)
    (rv32_i1_regs p "(b + 1)" ^ " /\\ " ^ rv32_i1_inv "c < b + 1" ^ " /\\ " ^
     rv32_intt_w)
    rv32_i1_frame;;

let rv32_intt_pass1_body_tac p groupw0 groupw1 tail =
  let args = [`a:int32`; `zetas:int32`; `x:num->int16`; `b:num`; `pc:num`] in
  let pcplus n = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n) in
  MAP_EVERY X_GEN_TAC args THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC (pcplus (rv32_i1_group1 p)) (rv32_ip1_mid p (rv32_ijcond 1)) THEN
  CONJ_TAC THENL
   [RV32_PIECE_TAC (SPECL args groupw0);
    ENSURES_SEQUENCE_TAC (pcplus (rv32_i1_tail p)) (rv32_ip1_mid p (rv32_ijcond 2)) THEN
    CONJ_TAC THENL
     [RV32_PIECE_TAC (SPECL args groupw1);
      RV32_PIECE_TAC (SPECL args tail)]];;

(* The whole first loop. *)
let rv32_intt_pass1_loop_goal p =
  rv32_isec_goal "a zetas:int32. !x:num->int16. !pc" (rv32_i1_hyps p) p.mc
    p.p1_head
    (rv32_i1_regs p "0" ^ " /\\ " ^ rv32_i1_inv "c < 0" ^ " /\\ " ^ rv32_intt_w)
    (rv32_i2_head p)
    (rv32_i2_regs p "a" ^ " /\\ " ^ rv32_i1_invall ^ " /\\ " ^ rv32_intt_w)
    rv32_i1_frame;;

let rv32_intt_pass1_loop_tac p body backedge exit =
  let pcplus n = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n) in
  MAP_EVERY X_GEN_TAC [`a:int32`; `zetas:int32`; `x:num->int16`; `pc:num`] THEN
  STRIP_TAC THEN
  ENSURES_WHILE_UP_TAC `8` (pcplus p.p1_head) (pcplus (rv32_i1_branch p))
    (parse_term("\\i s. " ^ rv32_i1_regs p "i" ^ " /\\ " ^ rv32_i1_inv "c < i" ^
                " /\\ " ^ rv32_intt_w)) THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    RV32_PIECE_TAC
      (SPECL [`a:int32`; `zetas:int32`; `x:num->int16`; `i:num`; `pc:num`] body);
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    RV32_PIECE_TAC
      (SPECL [`a:int32`; `zetas:int32`; `x:num->int16`; `i:num`; `pc:num`] backedge);
    RV32_PIECE_TAC ~table:rv32_intt_table
      (SPECL [`a:int32`; `zetas:int32`; `x:num->int16`; `8`; `pc:num`] exit)];;

(* ------------------------------------------------------------------------- *)
(* Second loop.                                                              *)
(* ------------------------------------------------------------------------- *)

let rv32_i2_inv cond = Printf.sprintf
  "(!r j. r < 8 /\\ j < 32
          ==> read (memory :> bytes16 (word_add a (word(2 * (j + 32 * r))))) s =
              if %s then rv32_mlkem_intt_l2 y j r else y (j + 32 * r))" cond;;

let rv32_i2_invall =
  "(!r j. r < 8 /\\ j < 32
          ==> read (memory :> bytes16 (word_add a (word(2 * (j + 32 * r))))) s =
              rv32_mlkem_intt_l2 y j r)";;

let rv32_i2_frame =
  "MAYCHANGE [PC; T1; T4; A3; A4; A5; A6; A7; S8; S9; S10; S11] ,,
   MAYCHANGE [memory :> bytes(a,512)] ,, MAYCHANGE [events]";;

let rv32_i2_vars = "a:int32. !y:num->int16. !i pc";;

let rv32_i2_hyps p = Printf.sprintf
  "aligned 2 a /\\ nonoverlapping ((word pc):int32,LENGTH %s) (a,512)" p.mc;;

let rv32_intt_pass2_body_goal p =
  rv32_isec_goal rv32_i2_vars ("i < 32 /\\ " ^ rv32_i2_hyps p) p.mc
    (rv32_i2_head p)
    (rv32_i2_regs p "word_add a (word(2 * i))" ^ " /\\ " ^ rv32_i2_inv "j < i")
    (rv32_i2_branch p)
    (rv32_i2_regs p "word_add a (word(2 * (i + 1)))" ^ " /\\ " ^
     rv32_i2_inv "j < i + 1")
    rv32_i2_frame;;

let rv32_intt_pass2_body_tac p =
  let n = p.p2_steps in
  let nload = n - 9 and nend = n - 1 in
  let sfin = mk_var("s" ^ string_of_int nend,`:riscvstate`) in
  MAP_EVERY X_GEN_TAC [`a:int32`; `y:num->int16`; `i:num`; `pc:num`] THEN
  REWRITE_TAC[fst p.exec] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `aligned 2 (word_add a (word(2 * i)):int32)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALIGNED_WORD_ADD_EQ; ALIGNED_WORD; DIMINDEX_32] THEN
    CONJ_TAC THENL
     [CONV_TAC NUM_DIVIDES_CONV;
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) then LABEL_TAC "memory_invariant" th else NO_TAC) THEN
  MAP_EVERY (fun r -> USE_THEN "memory_invariant" (fun th ->
     ASSUME_TAC
      (CONV_RULE(DEPTH_CONV NUM_MULT_CONV)
        (REWRITE_RULE[LT_REFL; LEFT_ADD_DISTRIB; MULT_CLAUSES; ADD_CLAUSES]
          (MP (SPECL [mk_small_numeral r; `i:num`] th)
              (CONJ (rv32_lt_th r 8) (ASSUME `i < 32`))))))) (0--7) THEN
  RISCV_STEPS_TAC p.exec (1--nload) THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       vfree_in (mk_var("s" ^ string_of_int nload,`:riscvstate`)) (concl th)
    then LABEL_TAC "prestore_memory" th else NO_TAC) THEN
  MAP_EVERY (fun k ->
    RISCV_STEP_TAC p.exec [] ("s" ^ string_of_int k) None
     (fun th -> LABEL_TAC ("store" ^ string_of_int (k - nload - 1)) th THEN STRIP_TAC))
   ((nload+1)--nend) THEN
  SUBGOAL_THEN
   (subst [sfin,`s:riscvstate`]
     `!r j. r < 8 /\ j < 32
            ==> read (memory :> bytes16 (word_add a (word(2 * (j + 32 * r))))) s =
                if j < i + 1 then rv32_mlkem_intt_l2 y j r else y (j + 32 * r)`)
  ASSUME_TAC THENL
   [RV32_NTT_STORED_CONTEXT_TAC sfin [`i < 32`] THEN
    MAP_EVERY X_GEN_TAC [`r:num`; `j:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[ARITH_RULE `j < i + 1 <=> j < i \/ j = i`] THEN
    ASM_CASES_TAC `j:num = i` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[LT_REFL] THEN
      SUBGOAL_THEN
       `r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7`
      MP_TAC THENL [UNDISCH_TAC `r < 8` THEN ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
      CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
      REWRITE_TAC[LEFT_ADD_DISTRIB; ADD_CLAUSES; MULT_CLAUSES] THEN
      CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
      RV32_NTT_STORED_VALUE_TAC THEN RV32_PLANTARD_FOLD_TAC THEN
      RV32_INTT_L2_EXPAND_TAC;
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY (fun q ->
        MP_TAC(SPECL [`a:int32`; `i:num`; `j:num`; `r:num`; mk_small_numeral q]
                     RV32_NTT_PASS1_COEFFICIENT_ORTHOGONAL) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
          DISCH_THEN(ASSUME_TAC o CONV_RULE(RAND_CONV RV32_NTT_PASS1_ADDR_CONV))])
       (0--7) THEN
      RV32_NTT_UNCHANGED_CHAIN_TAC 8 nload];
    ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC ("s" ^ string_of_int nend) THEN
  RISCV_STEP_TAC p.exec [] ("s" ^ string_of_int n) None (fun th -> STRIP_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;;

let rv32_intt_pass2_backedge_goal p =
  rv32_isec_goal rv32_i2_vars "0 < i /\\ i < 32" p.mc
    (rv32_i2_branch p)
    (rv32_i2_regs p "word_add a (word(2 * i))" ^ " /\\ " ^ rv32_i2_inv "j < i")
    (rv32_i2_head p)
    (rv32_i2_regs p "word_add a (word(2 * i))" ^ " /\\ " ^ rv32_i2_inv "j < i")
    rv32_i2_frame;;

let rv32_intt_pass2_backedge_tac p =
  MAP_EVERY X_GEN_TAC [`a:int32`; `y:num->int16`; `i:num`; `pc:num`] THEN
  REWRITE_TAC[fst p.exec] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(word_add a (word(2 * i)):int32 = word_add a (word 64))`
  ASSUME_TAC THENL
   [REWRITE_TAC[WORD_RULE
      `word_add a (word x):int32 = word_add a (word y) <=> (word x:int32) = word y`;
      WORD_EQ; DIMINDEX_32; CONG] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `2 * i < 4294967296` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[MOD_LT] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  RISCV_STEPS_TAC p.exec [1] THEN
  ENSURES_FINAL_STATE_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let rv32_intt_pass2_exit_goal p =
  rv32_isec_goal "a:int32. !y:num->int16. !pc" "" p.mc
    (rv32_i2_branch p)
    (rv32_i2_regs p "word_add a (word(2 * 32))" ^ " /\\ " ^ rv32_i2_inv "j < 32")
    (rv32_intt_core_end p) rv32_i2_invall
    rv32_i2_frame;;

let rv32_intt_pass2_exit_tac p =
  MAP_EVERY X_GEN_TAC [`a:int32`; `y:num->int16`; `pc:num`] THEN
  REWRITE_TAC[fst p.exec] THEN
  ENSURES_INIT_TAC "s0" THEN
  RISCV_STEPS_TAC p.exec [1] THEN
  ENSURES_FINAL_STATE_TAC THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (MAP_EVERY X_GEN_TAC [`r:num`; `j:num`] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) && vfree_in `s1:riscvstate` (concl th)
      then ACCEPT_TAC(REWRITE_RULE[ASSUME `j < 32`]
             (MP (SPECL [`r:num`; `j:num`] th)
                 (CONJ (ASSUME `r < 8`) (ASSUME `j < 32`))))
      else NO_TAC)));;

let rv32_intt_pass2_loop_goal p =
  rv32_isec_goal "a:int32. !y:num->int16. !pc" (rv32_i2_hyps p) p.mc
    (rv32_i2_head p)
    (rv32_i2_regs p "a" ^ " /\\
     (!r j. r < 8 /\\ j < 32
            ==> read (memory :> bytes16 (word_add a (word(2 * (j + 32 * r))))) s =
                y (j + 32 * r))")
    (rv32_intt_core_end p) rv32_i2_invall
    rv32_i2_frame;;

let rv32_intt_pass2_loop_tac p body backedge exit =
  MAP_EVERY X_GEN_TAC [`a:int32`; `y:num->int16`; `pc:num`] THEN
  REWRITE_TAC[fst p.exec] THEN REPEAT STRIP_TAC THEN
  ENSURES_WHILE_UP_TAC `32`
    (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral (rv32_i2_head p)))
    (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral (rv32_i2_branch p)))
    (parse_term("\\i s. " ^ rv32_i2_regs p "word_add a (word(2 * i))" ^ " /\\ " ^
                rv32_i2_inv "j < i")) THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_ADD_0; MULT_CLAUSES; ARITH_RULE `~(j < 0)`];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC
     (SPECL [`a:int32`; `y:num->int16`; `i:num`; `pc:num`] body) THEN
    ASM_REWRITE_TAC[fst p.exec];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC
     (SPECL [`a:int32`; `y:num->int16`; `i:num`; `pc:num`] backedge) THEN
    ASM_REWRITE_TAC[];
    MATCH_ACCEPT_TAC (SPECL [`a:int32`; `y:num->int16`; `pc:num`] exit)];;

(* ------------------------------------------------------------------------- *)
(* Setup and the complete transform.                                         *)
(* ------------------------------------------------------------------------- *)

let rv32_intt_input =
  "(!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2 * i)))) s = x i)";;

let rv32_intt_setup_goal p =
  rv32_isec_goal "a zetas:int32. !x:num->int16. !pc" "" p.mc 52
    ("C_ARGUMENTS [a; zetas] s /\\ " ^ rv32_intt_input)
    p.p1_head
    (rv32_i1_regs p "0" ^ " /\\ " ^ rv32_intt_input)
    "MAYCHANGE [PC; T0; T2; T3; T4] ,, MAYCHANGE [events]";;

let rv32_intt_setup_tac p =
  let n = (p.p1_head - 52) / 4 in
  REWRITE_TAC[fst p.exec; C_ARGUMENTS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  RISCV_STEPS_TAC p.exec (1--n) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0; MULT_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV;;

(* The first loop's input layout from the flat input array. *)
let RV32_INTT_FLAT_INPUT_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LT] THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && length(fst(strip_forall(concl th))) = 1
    then MATCH_MP_TAC th else NO_TAC) THEN
  ASM_ARITH_TAC;;

(* The second loop's input layout from the first loop's output layout. *)
let RV32_INTT_P12_TAC =
  MAP_EVERY X_GEN_TAC [`r:num`; `j:num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`j:num`; `r:num`] RV32_INTT_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN BETA_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `j + 32 * r` then
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [SYM th]
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && length(fst(strip_forall(concl th))) = 3
    then MATCH_MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[];;

rv32_implies_tacs :=
  !rv32_implies_tacs @ [RV32_INTT_P12_TAC; RV32_INTT_FLAT_INPUT_TAC];;

(* The output of the second loop in the flat array, with its congruence and
   bound from `RV32_MLKEM_INTT_LAYOUT_CORRECT`. *)
let RV32_INTT_FINAL_TAC =
  GEN_TAC THEN BETA_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(MP (SPEC `i:num` RV32_INTT_OUTPUT_INDEX) (ASSUME `i < 256`)) THEN
  ABBREV_TAC `j = i MOD 32` THEN ABBREV_TAC `r = i DIV 32` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> rand(concl th) = `i:num`)) THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && length(fst(strip_forall(concl th))) = 2
    then MP_TAC(SPECL [`r:num`; `j:num`] th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(SPEC `x:num->int16` RV32_MLKEM_INTT_LAYOUT_CORRECT) THEN
  ASM_REWRITE_TAC[];;

let rv32_intt_core_goal p =
  parse_term(Printf.sprintf
   "!a z:int32. !x:num->int16. !pc:num.
      aligned 2 a /\\ aligned 4 z /\\
      nonoverlapping ((word pc):int32,LENGTH %s) (a,512) /\\
      nonoverlapping (a,512) (z,508)
      ==> ensures riscv
        (\\s. aligned_bytes_loaded s (word pc) %s /\\
             read PC s = word (pc + 52) /\\
             C_ARGUMENTS [a; z] s /\\
             (!i. i < 256 ==>
               read(memory :> bytes16(word_add a (word(2 * i)))) s = x i) /\\
             (!i. i < 127 ==>
               read(memory :> bytes32(word_add z (word(4 * i)))) s =
               iword(EL i rv32_mlkem_intt_zetas)))
        (\\s. read PC s = word (pc + %d) /\\
             !i. i < 256 ==>
               let zi = read(memory :> bytes16(word_add a (word(2 * i)))) s in
               (ival zi == inverse_ntt (ival o x) i) (mod &3329) /\\
               abs(ival zi) <= &1664)
        (MAYCHANGE [PC; T0; T1; T2; T3; T4; T5; T6; A0; A1; A2; A3; A4; A5; A6; A7;
                    S0; S1; S2; S3; S4; S5; S6; S7; S8; S9; S10; S11] ,,
         MAYCHANGE [memory :> bytes(a,512)] ,,
         MAYCHANGE [events])"
   p.mc p.mc (rv32_intt_core_end p));;

let rv32_intt_core_tac p setup pass1 pass2 =
  let pcplus n = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n) in
  MAP_EVERY X_GEN_TAC [`a:int32`; `zetas:int32`; `x:num->int16`; `pc:num`] THEN
  STRIP_TAC THEN
  W(fun (asl,w) ->
    let s,b = dest_abs(rand(rator(rator w))) in
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC (mk_abs(s, list_mk_conj(conjuncts b @
                                       [rv32_table_term rv32_intt_table s])))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:riscvstate` THEN BETA_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RV32_MLKEM_INTT_TABLE_INTRO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  let setup = SPECL [`a:int32`; `zetas:int32`; `x:num->int16`; `pc:num`] setup
  and pass1 = SPECL [`a:int32`; `zetas:int32`; `x:num->int16`; `pc:num`] pass1
  and pass2 = SPECL [`a:int32`;
                     `\n. rv32_mlkem_intt_l1 x (n DIV 32) (n MOD 2) ((n MOD 32) DIV 2)`;
                     `pc:num`] pass2 in
  let tbl = rv32_intt_table in
  ENSURES_SEQUENCE_TAC (pcplus p.p1_head) (rv32_mid tbl setup) THEN CONJ_TAC THENL
   [RV32_PIECE_TAC ~table:tbl setup; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (pcplus (rv32_i2_head p)) (rv32_mid tbl pass1) THEN
  CONJ_TAC THENL
   [RV32_PIECE_TAC pass1;
    RV32_PIECE_TAC ~table:tbl ~posttac:RV32_INTT_FINAL_TAC pass2];;
