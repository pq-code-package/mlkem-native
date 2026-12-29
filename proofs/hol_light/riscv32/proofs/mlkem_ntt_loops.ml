(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Loop theorems of the RV32 ML-KEM forward NTT.                            *)
(* ========================================================================= *)

(* This file states and proves the section theorems of the forward NTT from a
   description of the routine (`rv32_ntt_profile`):

   - `..._setup`: load the seven first-loop twiddles into S0-S6.
   - First loop, layers 1-3: `..._pass1_body` for one offset j, then
     `..._pass1_backedge`, `..._pass1_exit` and `..._pass1_loop`.
   - Second loop, layers 4-7: `..._pass2_group` for the sixteen coefficients
     with one offset j in one block, with its twiddles read from the zeta
     table in `..._pass2_groupw`; `..._pass2_tail` advances the pointers;
     `..._pass2_body` joins two groups and the tail, and `..._pass2_loop`
     runs the eight blocks.
   - `..._core`: the complete transform, using `RV32_MLKEM_NTT_LAYOUT_CORRECT`.

   Every body is simulated once with a symbolic iteration index, so the
   proof never unrolls a loop. *)

needs "mlkem_native/riscv32/proofs/mlkem_ntt_arithmetic.ml";;

type rv32_ntt_profile =
  { mc : string;                        (* name of the code constant *)
    exec : thm * thm option array;      (* its execution theorem *)
    p1_head : int;                      (* offset of the first loop *)
    p1_steps : int;                     (* instructions of its body *)
    g_steps : int };;                   (* instructions of a group *)

let rv32_p1_branch p = p.p1_head + 4 * p.p1_steps;;
let rv32_p2_head p = rv32_p1_branch p + 12;;
let rv32_p2_group1 p = rv32_p2_head p + 4 * p.g_steps;;
let rv32_p2_tail p = rv32_p2_group1 p + 4 * p.g_steps;;
let rv32_p2_branch p = rv32_p2_tail p + 8;;
let rv32_ntt_core_end p = rv32_p2_branch p + 4;;

let rv32_t0 = "read T0 s = word 218169344 /\\ ";;

let rv32_ntt_table = `rv32_mlkem_ntt_zetas`;;

let RV32_MLKEM_NTT_TABLE_READ =
  GEN `zetas:int32`
   (REWRITE_RULE[RV32_MLKEM_NTT_ZETAS_LENGTH]
     (SPECL [`zetas:int32`; rv32_ntt_table] RV32_WORDLIST_TABLE_READ));;

let RV32_MLKEM_NTT_TABLE_INTRO =
  GEN `zetas:int32`
   (REWRITE_RULE[RV32_MLKEM_NTT_ZETAS_LENGTH]
     (SPECL [`zetas:int32`; rv32_ntt_table] RV32_WORDLIST_TABLE_INTRO));;

let rv32_ntt_w = "wordlist_from_memory(zetas,127) s:int32 list = MAP iword rv32_mlkem_ntt_zetas";;

(* A section theorem `!vars. hyps ==> ensures riscv pre post frame` between
   two offsets; with `paren`, the table assertion is a separate final
   conjunct of both assertions. *)
let rv32_sec_goal ?(paren=false) vars hyps mc pcs pre pce post frame =
  let wrap pc body =
    let a = Printf.sprintf
      "aligned_bytes_loaded s (word pc) %s /\\ read PC s = word(pc + %d) /\\ %s"
      mc pc body in
    if paren then Printf.sprintf "(%s) /\\ %s" a rv32_ntt_w else a in
  parse_term(Printf.sprintf "!%s. %s ensures riscv (\\s. %s) (\\s. %s) (%s)"
    vars (if hyps = "" then "" else hyps ^ " ==>")
    (wrap pcs pre) (wrap pce post) frame);;

(* ------------------------------------------------------------------------- *)
(* First loop.                                                               *)
(* ------------------------------------------------------------------------- *)

let rv32_p1_regs ?(z="z") p t4 t3 = Printf.sprintf
  "%sread S0 s = word 2230699446 /\\ read S1 s = word 3328631909 /\\
   read S2 s = word 4243360600 /\\ read S3 s = word 3408622288 /\\
   read S4 s = word 812805466 /\\ read S5 s = word 2447447570 /\\
   read S6 s = word 1094061961 /\\
   read A0 s = a /\\ read A1 s = %s /\\ read T4 s = %s /\\ read T3 s = %s"
  rv32_t0 z t4 t3;;

let rv32_p1_inv cond = Printf.sprintf
  "(!r j. r < 8 /\\ j < 32
          ==> read (memory :> bytes16 (word_add a (word(2 * (j + 32 * r))))) s =
              if %s then rv32_mlkem_ntt_l1 x j r else x (j + 32 * r))" cond;;

let rv32_p1_invall =
  "(!r j. r < 8 /\\ j < 32
          ==> read (memory :> bytes16 (word_add a (word(2 * (j + 32 * r))))) s =
              rv32_mlkem_ntt_l1 x j r)";;

let rv32_p1_frame =
  "MAYCHANGE [PC; T1; T3; T4; A3; A4; A5; A6; A7; S8; S9; S10; S11] ,,
   MAYCHANGE [memory :> bytes(a,512)] ,, MAYCHANGE [events]";;

let rv32_p1_vars = "a z:int32. !x:num->int16. !i pc";;

let rv32_p1_hyps p = Printf.sprintf
  "aligned 2 a /\\ nonoverlapping ((word pc):int32,LENGTH %s) (a,512)" p.mc;;

let rv32_ntt_pass1_body_goal p =
  rv32_sec_goal rv32_p1_vars ("i < 32 /\\ " ^ rv32_p1_hyps p) p.mc
    p.p1_head
    (rv32_p1_regs p "word_add a (word(2 * i))" "word_add a (word 64)" ^ " /\\ " ^
     rv32_p1_inv "j < i")
    (rv32_p1_branch p)
    (rv32_p1_regs p "word_add a (word(2 * (i + 1)))" "word_add a (word 64)" ^ " /\\ " ^
     rv32_p1_inv "j < i + 1")
    rv32_p1_frame;;

let RV32_NTT_PASS1_ORTHOGONAL_FACTS_TAC =
  MAP_EVERY (fun q ->
    MP_TAC(SPECL [`a:int32`; `i:num`; `j:num`; `r:num`; mk_small_numeral q]
                 RV32_NTT_PASS1_COEFFICIENT_ORTHOGONAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN(ASSUME_TAC o CONV_RULE(RAND_CONV RV32_NTT_PASS1_ADDR_CONV))])
   (0--7);;

let rv32_ntt_pass1_body_tac p =
  let n = p.p1_steps in
  let nload = n - 9 and nend = n - 1 in
  let sfin = mk_var("s" ^ string_of_int nend,`:riscvstate`) in
  MAP_EVERY X_GEN_TAC [`a:int32`; `z:int32`; `x:num->int16`; `i:num`; `pc:num`] THEN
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
                if j < i + 1 then rv32_mlkem_ntt_l1 x j r else x (j + 32 * r)`)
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
      RV32_NTT_L1_EXPAND_TAC;
      ASM_REWRITE_TAC[] THEN RV32_NTT_PASS1_ORTHOGONAL_FACTS_TAC THEN
      RV32_NTT_UNCHANGED_CHAIN_TAC 8 nload];
    ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC ("s" ^ string_of_int nend) THEN
  RISCV_STEP_TAC p.exec [] ("s" ^ string_of_int n) None (fun th -> STRIP_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;;

let rv32_ntt_pass1_backedge_goal p =
  rv32_sec_goal rv32_p1_vars "0 < i /\\ i < 32" p.mc
    (rv32_p1_branch p)
    (rv32_p1_regs p "word_add a (word(2 * i))" "word_add a (word 64)" ^ " /\\ " ^
     rv32_p1_inv "j < i")
    p.p1_head
    (rv32_p1_regs p "word_add a (word(2 * i))" "word_add a (word 64)" ^ " /\\ " ^
     rv32_p1_inv "j < i")
    rv32_p1_frame;;

let rv32_ntt_pass1_backedge_tac p =
  MAP_EVERY X_GEN_TAC [`a:int32`; `z:int32`; `x:num->int16`; `i:num`; `pc:num`] THEN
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

let rv32_ntt_pass1_exit_goal p =
  rv32_sec_goal "a z:int32. !x:num->int16. !pc" "" p.mc
    (rv32_p1_branch p)
    (rv32_p1_regs p "word_add a (word(2 * 32))" "word_add a (word 64)" ^ " /\\ " ^
     rv32_p1_inv "j < 32")
    (rv32_p2_head p)
    (rv32_p1_regs p "a" "word_add a (word 512)" ^ " /\\ " ^ rv32_p1_invall)
    rv32_p1_frame;;

let rv32_ntt_pass1_exit_tac p =
  MAP_EVERY X_GEN_TAC [`a:int32`; `z:int32`; `x:num->int16`; `pc:num`] THEN
  REWRITE_TAC[fst p.exec] THEN
  ENSURES_INIT_TAC "s0" THEN
  RISCV_STEPS_TAC p.exec (1--3) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[WORD_ADD_0] THEN NO_TAC) ORELSE
   (MAP_EVERY X_GEN_TAC [`r:num`; `j:num`] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) && vfree_in `s3:riscvstate` (concl th)
      then ACCEPT_TAC(REWRITE_RULE[ASSUME `j < 32`]
             (MP (SPECL [`r:num`; `j:num`] th)
                 (CONJ (ASSUME `r < 8`) (ASSUME `j < 32`))))
      else NO_TAC)));;

let rv32_ntt_pass1_loop_goal p =
  rv32_sec_goal "a z:int32. !x:num->int16. !pc" (rv32_p1_hyps p) p.mc
    p.p1_head
    (rv32_p1_regs p "a" "word_add a (word 64)" ^ " /\\
     (!r j. r < 8 /\\ j < 32
            ==> read (memory :> bytes16 (word_add a (word(2 * (j + 32 * r))))) s =
                x (j + 32 * r))")
    (rv32_p2_head p)
    (rv32_p1_regs p "a" "word_add a (word 512)" ^ " /\\ " ^ rv32_p1_invall)
    rv32_p1_frame;;

let rv32_ntt_pass1_loop_tac p body backedge exit =
  MAP_EVERY X_GEN_TAC [`a:int32`; `z:int32`; `x:num->int16`; `pc:num`] THEN
  REWRITE_TAC[fst p.exec] THEN REPEAT STRIP_TAC THEN
  ENSURES_WHILE_UP_TAC `32`
    (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral p.p1_head))
    (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral (rv32_p1_branch p)))
    (parse_term("\\i s. " ^
       rv32_p1_regs p "word_add a (word(2 * i))" "word_add a (word 64)" ^ " /\\ " ^
       rv32_p1_inv "j < i")) THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_ADD_0; MULT_CLAUSES; ARITH_RULE `~(j < 0)`];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC
     (SPECL [`a:int32`; `z:int32`; `x:num->int16`; `i:num`; `pc:num`] body) THEN
    ASM_REWRITE_TAC[fst p.exec];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC
     (SPECL [`a:int32`; `z:int32`; `x:num->int16`; `i:num`; `pc:num`] backedge) THEN
    ASM_REWRITE_TAC[];
    MATCH_ACCEPT_TAC
     (SPECL [`a:int32`; `z:int32`; `x:num->int16`; `pc:num`] exit)];;

(* ------------------------------------------------------------------------- *)
(* Second loop.                                                              *)
(* ------------------------------------------------------------------------- *)

let rv32_p2_inv cond = Printf.sprintf
  "(!c k q. c < 8 /\\ k < 2 /\\ q < 16
      ==> read (memory :> bytes16 (word_add a (word(2 * (32 * c + k + 2 * q))))) s =
          if %s then rv32_mlkem_ntt_l2 y c k q else y (32 * c + k + 2 * q))" cond;;

let rv32_p2_invall =
  "(!c k q. c < 8 /\\ k < 2 /\\ q < 16
      ==> read (memory :> bytes16 (word_add a (word(2 * (32 * c + k + 2 * q))))) s =
          rv32_mlkem_ntt_l2 y c k q)";;

let rv32_p2_frame =
  "MAYCHANGE [PC; T1; T4; A1; A2; A3; A4; A5; A6; A7;
              S0; S1; S2; S3; S4; S5; S6; S7; S8; S9; S10; S11] ,,
   MAYCHANGE [memory :> bytes(a,512)] ,, MAYCHANGE [events]";;

(* Registers with the twiddle pointer given directly (`z`), or as the block's
   position in the table at `zetas`. *)
let rv32_p2_regs_z p = Printf.sprintf
  "%sread A0 s = a /\\ read A1 s = z /\\
   read T4 s = word_add a (word(64 * b)) /\\ read T3 s = word_add a (word 512)"
  rv32_t0;;

let rv32_p2_regs p b = Printf.sprintf
  "%sread A0 s = a /\\ read A1 s = word_add zetas (word(28 + 60 * %s)) /\\
   read T4 s = word_add a (word(64 * %s)) /\\ read T3 s = word_add a (word 512)"
  rv32_t0 b b;;

let rv32_p2_vars = "a zetas:int32. !y:num->int16. !b pc";;

let rv32_p2_hyps p = Printf.sprintf
  "aligned 2 a /\\ aligned 4 zetas /\\
   nonoverlapping ((word pc):int32,LENGTH %s) (a,512) /\\
   nonoverlapping (a,512) (zetas,508)" p.mc;;

let rv32_jcond jj = Printf.sprintf "c < b \\/ c = b /\\ k < %d" jj;;

(* The group of offset jj, with the fifteen twiddles at z given directly. *)
let rv32_ntt_pass2_group_goal p jj =
  let pcs = if jj = 0 then rv32_p2_head p else rv32_p2_group1 p in
  rv32_sec_goal "a z:int32. !y:num->int16. !b pc"
    (Printf.sprintf "aligned 2 a /\\ aligned 4 z /\\ b < 8 /\\
                     nonoverlapping ((word pc):int32,LENGTH %s) (a,512)" p.mc)
    p.mc pcs
    (rv32_p2_regs_z p ^ " /\\
     (!k. k < 15 ==> read (memory :> bytes32 (word_add z (word(4 * k)))) s =
                     rv32_mlkem_ntt_tw b k) /\\ " ^ rv32_p2_inv (rv32_jcond jj))
    (pcs + 4 * p.g_steps)
    (rv32_p2_regs_z p ^ " /\\ " ^ rv32_p2_inv (rv32_jcond (jj + 1)))
    "MAYCHANGE [PC; T1; A2; A3; A4; A5; A6; A7;
                S0; S1; S2; S3; S4; S5; S6; S7; S8; S9; S10; S11] ,,
     MAYCHANGE [memory :> bytes(a,512)] ,, MAYCHANGE [events]";;

let RV32_NTT_PASS2_ORTHOGONAL_FACTS_TAC jj =
  MAP_EVERY (fun q ->
    MP_TAC(SPECL [`a:int32`; `c:num`; `k:num`; `q:num`; `b:num`;
                  mk_small_numeral jj; mk_small_numeral q]
                 RV32_NTT_PASS2_COEFFICIENT_ORTHOGONAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN(ASSUME_TAC o CONV_RULE(RAND_CONV
        (DEPTH_CONV NUM_RED_CONV THENC ONCE_DEPTH_CONV RV32_NTT_PASS2_ADDR_CONV)))])
   (0--15);;

let rv32_ntt_pass2_group_tac p jj =
  let n = p.g_steps in
  let nload = n - 16 in
  let sfin = mk_var("s" ^ string_of_int n,`:riscvstate`) in
  let jt = mk_small_numeral jj and jt1 = mk_small_numeral (jj + 1) in
  MAP_EVERY X_GEN_TAC [`a:int32`; `z:int32`; `y:num->int16`; `b:num`; `pc:num`] THEN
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
             if c < b \/ c = b /\ k < J then rv32_mlkem_ntt_l2 y c k q
             else y (32 * c + k + 2 * q)`)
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
      RV32_NTT_L2_EXPAND_TAC;
      SUBGOAL_THEN
       (subst [jt,`J:num`; jt1,`J1:num`]
         `(c < b \/ c = b /\ k < J1) <=> (c < b \/ c = b /\ k < J)`)
      SUBST1_TAC THENL
       [UNDISCH_TAC (subst [jt,`J:num`] `~(c:num = b /\ k:num = J)`) THEN
        ARITH_TAC; ALL_TAC] THEN
      RV32_NTT_PASS2_ORTHOGONAL_FACTS_TAC jj THEN
      RV32_NTT_UNCHANGED_CHAIN_TAC 16 nload];
    ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC ("s" ^ string_of_int n) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* The same group with its twiddles read from the table. *)
let rv32_ntt_pass2_groupw_goal p jj =
  let pcs = if jj = 0 then rv32_p2_head p else rv32_p2_group1 p in
  rv32_sec_goal ~paren:true rv32_p2_vars ("b < 8 /\\ " ^ rv32_p2_hyps p) p.mc pcs
    (rv32_p2_regs p "b" ^ " /\\ " ^ rv32_p2_inv (rv32_jcond jj))
    (pcs + 4 * p.g_steps)
    (rv32_p2_regs p "b" ^ " /\\ " ^ rv32_p2_inv (rv32_jcond (jj + 1)))
    rv32_p2_frame;;

let rv32_ntt_pass2_groupw_tac group =
  MAP_EVERY X_GEN_TAC [`a:int32`; `zetas:int32`; `y:num->int16`; `b:num`; `pc:num`] THEN
  STRIP_TAC THEN
  let gth = SPECL [`a:int32`; `word_add zetas (word(28 + 60 * b)):int32`;
                   `y:num->int16`; `b:num`; `pc:num`] group in
  let ens = rv32_ens gth in
  let s,pbody = dest_abs(rand(rator(rator ens))) and frm = rand ens in
  let pre' = mk_abs(s, mk_conj(pbody, rv32_table_term rv32_ntt_table s)) in
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frm THEN
  CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC pre' THEN CONJ_TAC THENL
   [X_GEN_TAC `s:riscvstate` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `word_add (word_add zetas (word (28 + 60 * b))) (word (4 * k)):int32 =
      word_add zetas (word(4 * (7 + 15 * b + k)))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[rv32_mlkem_ntt_tw] THEN
    MATCH_MP_TAC RV32_MLKEM_NTT_TABLE_READ THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    RV32_MLKEM_TABLE_INVARIANT_TAC THEN MATCH_MP_TAC gth THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ALIGNED_WORD_ADD_EQ; ALIGNED_WORD; DIMINDEX_32] THEN
    CONJ_TAC THENL
     [CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN CONV_TAC NUM_DIVIDES_CONV;
      REWRITE_TAC[ARITH_RULE `28 + 60 * b = 4 * (7 + 15 * b)`] THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]]];;

let rv32_ntt_pass2_tail_goal p =
  rv32_sec_goal ~paren:true rv32_p2_vars ("b < 8 /\\ " ^ rv32_p2_hyps p) p.mc
    (rv32_p2_tail p)
    (rv32_p2_regs p "b" ^ " /\\ " ^ rv32_p2_inv (rv32_jcond 2))
    (rv32_p2_branch p)
    (rv32_p2_regs p "(b + 1)" ^ " /\\ " ^ rv32_p2_inv "c < b + 1")
    rv32_p2_frame;;

let rv32_ntt_pass2_tail_tac p =
  MAP_EVERY X_GEN_TAC [`a:int32`; `zetas:int32`; `y:num->int16`; `b:num`; `pc:num`] THEN
  STRIP_TAC THEN RV32_MLKEM_TABLE_INVARIANT_TAC THEN
  REWRITE_TAC[fst p.exec] THEN
  ENSURES_INIT_TAC "s0" THEN
  RISCV_STEPS_TAC p.exec (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE RV32_INV_TAC ORELSE RV32_WORD_ADDR_TAC);;

let rv32_ntt_pass2_backedge_goal p =
  rv32_sec_goal ~paren:true rv32_p2_vars ("0 < b /\\ b < 8 /\\ " ^ rv32_p2_hyps p)
    p.mc (rv32_p2_branch p)
    (rv32_p2_regs p "b" ^ " /\\ " ^ rv32_p2_inv "c < b")
    (rv32_p2_head p)
    (rv32_p2_regs p "b" ^ " /\\ " ^ rv32_p2_inv "c < b")
    rv32_p2_frame;;

let rv32_ntt_pass2_backedge_tac p =
  MAP_EVERY X_GEN_TAC [`a:int32`; `zetas:int32`; `y:num->int16`; `b:num`; `pc:num`] THEN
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

let rv32_ntt_pass2_exit_goal p =
  rv32_sec_goal ~paren:true rv32_p2_vars ("b = 8 /\\ " ^ rv32_p2_hyps p)
    p.mc (rv32_p2_branch p)
    (rv32_p2_regs p "b" ^ " /\\ " ^ rv32_p2_inv "c < b")
    (rv32_ntt_core_end p) rv32_p2_invall
    rv32_p2_frame;;

let rv32_ntt_pass2_exit_tac p =
  MAP_EVERY X_GEN_TAC [`a:int32`; `zetas:int32`; `y:num->int16`; `b:num`; `pc:num`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RV32_MLKEM_TABLE_INVARIANT_TAC THEN
  REWRITE_TAC[fst p.exec] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_RED_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  RISCV_STEPS_TAC p.exec [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE RV32_INV_TAC);;

let rv32_p2_mid p cond =
  parse_term("\\s:riscvstate. " ^ rv32_p2_regs p "b" ^ " /\\ " ^ rv32_p2_inv cond ^
             " /\\ " ^ rv32_ntt_w);;

let rv32_ntt_pass2_body_goal p =
  rv32_sec_goal rv32_p2_vars ("b < 8 /\\ " ^ rv32_p2_hyps p) p.mc
    (rv32_p2_head p)
    (rv32_p2_regs p "b" ^ " /\\ " ^ rv32_p2_inv "c < b" ^ " /\\ " ^ rv32_ntt_w)
    (rv32_p2_branch p)
    (rv32_p2_regs p "(b + 1)" ^ " /\\ " ^ rv32_p2_inv "c < b + 1" ^ " /\\ " ^ rv32_ntt_w)
    rv32_p2_frame;;

let rv32_ntt_pass2_body_tac p groupw0 groupw1 tail =
  let args = [`a:int32`; `zetas:int32`; `y:num->int16`; `b:num`; `pc:num`] in
  let pcplus n = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n) in
  MAP_EVERY X_GEN_TAC args THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC (pcplus (rv32_p2_group1 p)) (rv32_p2_mid p (rv32_jcond 1)) THEN
  CONJ_TAC THENL
   [RV32_PIECE_TAC (SPECL args groupw0);
    ENSURES_SEQUENCE_TAC (pcplus (rv32_p2_tail p)) (rv32_p2_mid p (rv32_jcond 2)) THEN
    CONJ_TAC THENL
     [RV32_PIECE_TAC (SPECL args groupw1);
      RV32_PIECE_TAC (SPECL args tail)]];;

(* The whole second loop, for any output y of the first. *)
let rv32_ntt_pass2_loop_goal p =
  rv32_sec_goal "a zetas:int32. !y:num->int16. !pc" (rv32_p2_hyps p) p.mc
    (rv32_p2_head p)
    (rv32_p2_regs p "0" ^ " /\\ " ^ rv32_p2_inv "c < 0" ^ " /\\ " ^ rv32_ntt_w)
    (rv32_ntt_core_end p)
    (rv32_p2_invall ^ " /\\ " ^ rv32_ntt_w)
    rv32_p2_frame;;

let rv32_ntt_pass2_loop_tac p body backedge exit =
  let pcplus n = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n) in
  MAP_EVERY X_GEN_TAC [`a:int32`; `zetas:int32`; `y:num->int16`; `pc:num`] THEN
  STRIP_TAC THEN
  ENSURES_WHILE_UP_TAC `8` (pcplus (rv32_p2_head p)) (pcplus (rv32_p2_branch p))
    (parse_term("\\i s. " ^ rv32_p2_regs p "i" ^ " /\\ " ^ rv32_p2_inv "c < i" ^
                " /\\ " ^ rv32_ntt_w)) THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    RV32_PIECE_TAC
      (SPECL [`a:int32`; `zetas:int32`; `y:num->int16`; `i:num`; `pc:num`] body);
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    RV32_PIECE_TAC
      (SPECL [`a:int32`; `zetas:int32`; `y:num->int16`; `i:num`; `pc:num`] backedge);
    RV32_PIECE_TAC
      (SPECL [`a:int32`; `zetas:int32`; `y:num->int16`; `8`; `pc:num`] exit)];;

(* ------------------------------------------------------------------------- *)
(* Twiddle loads and the complete transform.                                 *)
(* ------------------------------------------------------------------------- *)

let rv32_ntt_input =
  "(!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2 * i)))) s = x i)";;

let rv32_ntt_setup_goal p =
  rv32_sec_goal "a zetas:int32. !x:num->int16. !pc" "aligned 4 zetas" p.mc 52
    ("C_ARGUMENTS [a; zetas] s /\\ " ^ rv32_ntt_input ^ " /\\ " ^ rv32_ntt_w)
    p.p1_head
    (rv32_p1_regs ~z:"word_add zetas (word 28)" p "a" "word_add a (word 64)" ^ " /\\ " ^ rv32_ntt_input)
    "MAYCHANGE [PC; T0; S0; S1; S2; S3; S4; S5; S6; A1; T4; T3] ,,
     MAYCHANGE [events]";;

let rv32_ntt_setup_tac p =
  let n = (p.p1_head - 52) / 4 in
  REWRITE_TAC[fst p.exec; C_ARGUMENTS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th ->
    if concl th = rv32_table_term rv32_ntt_table `s0:riscvstate` then
      MAP_EVERY (fun i ->
        ASSUME_TAC
         (REWRITE_RULE[WORD_ADD_0]
           (CONV_RULE(DEPTH_CONV NUM_MULT_CONV THENC
                      REWRITE_CONV[rv32_mlkem_ntt_zetas] THENC
                      ONCE_DEPTH_CONV EL_CONV THENC
                      ONCE_DEPTH_CONV WORD_IWORD_CONV)
             (MP (SPECL [`zetas:int32`; `s0:riscvstate`; mk_small_numeral i]
                    RV32_MLKEM_NTT_TABLE_READ)
                 (CONJ th (rv32_lt_th i 127)))))) (0--6)
    else NO_TAC) THEN
  RISCV_STEPS_TAC p.exec (1--n) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV;;

(* The first loop's input layout from the flat input array. *)
let RV32_NTT_FLAT_INPUT_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && length(fst(strip_forall(concl th))) = 1
    then MATCH_MP_TAC th else NO_TAC) THEN
  ASM_ARITH_TAC;;

(* The second loop's input layout from the first loop's output layout. *)
let RV32_NTT_P12_TAC =
  MAP_EVERY X_GEN_TAC [`c:num`; `k:num`; `q:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[LT] THEN
  MP_TAC(SPECL [`c:num`; `k:num`; `q:num`] RV32_NTT_MOD_DIV_32) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  SUBST1_TAC(ARITH_RULE `32 * c + k + 2 * q = (k + 2 * q) + 32 * c`) THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && length(fst(strip_forall(concl th))) = 2
    then MATCH_MP_TAC th else NO_TAC) THEN
  ASM_ARITH_TAC;;

rv32_implies_tacs := !rv32_implies_tacs @ [RV32_NTT_P12_TAC; RV32_NTT_FLAT_INPUT_TAC];;

(* The output of the second loop in the flat array, with its congruence and
   bound from `RV32_MLKEM_NTT_LAYOUT_CORRECT`. *)
let RV32_NTT_FINAL_TAC =
  GEN_TAC THEN BETA_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(MP (SPEC `i:num` RV32_NTT_INDEX_SPLIT) (ASSUME `i < 256`)) THEN
  ABBREV_TAC `c = i DIV 32` THEN ABBREV_TAC `k = i MOD 2` THEN
  ABBREV_TAC `q = (i MOD 32) DIV 2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> rand(concl th) = `i:num`)) THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && length(fst(strip_forall(concl th))) = 3
    then MP_TAC(SPECL [`c:num`; `k:num`; `q:num`] th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(MP (SPEC `x:num->int16` RV32_MLKEM_NTT_LAYOUT_CORRECT)
            (ASSUME `!i. i < 256 ==> abs(ival((x:num->int16) i)) <= &3328`)) THEN
  DISCH_THEN(MP_TAC o SPECL [`c:num`; `k:num`; `q:num`]) THEN
  ASM_REWRITE_TAC[];;

let rv32_ntt_core_goal p =
  parse_term(Printf.sprintf
   "!a zetas:int32. !x:num->int16. !pc:num.
      aligned 2 a /\\ aligned 4 zetas /\\
      nonoverlapping ((word pc):int32,LENGTH %s) (a,512) /\\
      nonoverlapping (a,512) (zetas,508)
      ==> ensures riscv
        (\\s. aligned_bytes_loaded s (word pc) %s /\\
             read PC s = word (pc + 52) /\\
             C_ARGUMENTS [a; zetas] s /\\
             (!i. i < 256 ==>
               read(memory :> bytes16(word_add a (word(2 * i)))) s = x i) /\\
             (!i. i < 127 ==>
               read(memory :> bytes32(word_add zetas (word(4 * i)))) s =
               iword(EL i rv32_mlkem_ntt_zetas)))
        (\\s. read PC s = word (pc + %d) /\\
             ((!i. i < 256 ==> abs(ival(x i)) <= &3328)
              ==> !i. i < 256 ==>
                    let zi = read(memory :> bytes16(word_add a (word(2 * i)))) s in
                    (ival zi == forward_ntt (ival o x) i) (mod &3329) /\\
                    abs(ival zi) <= &14984))
        (MAYCHANGE [PC; T0; T1; T2; T3; T4; T5; T6; A0; A1; A2; A3; A4; A5; A6; A7;
                    S0; S1; S2; S3; S4; S5; S6; S7; S8; S9; S10; S11] ,,
         MAYCHANGE [memory :> bytes(a,512)] ,,
         MAYCHANGE [events])"
   p.mc p.mc (rv32_ntt_core_end p));;

let rv32_ntt_core_tac p setup pass1 pass2 =
  let pcplus n = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n) in
  MAP_EVERY X_GEN_TAC [`a:int32`; `zetas:int32`; `x:num->int16`; `pc:num`] THEN
  STRIP_TAC THEN
  W(fun (asl,w) ->
    let s,b = dest_abs(rand(rator(rator w))) in
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC (mk_abs(s, list_mk_conj(conjuncts b @
                                       [rv32_table_term rv32_ntt_table s])))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:riscvstate` THEN BETA_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RV32_MLKEM_NTT_TABLE_INTRO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  let setup = SPECL [`a:int32`; `zetas:int32`; `x:num->int16`; `pc:num`] setup
  and pass1 = SPECL [`a:int32`; `word_add zetas (word 28):int32`;
                     `x:num->int16`; `pc:num`] pass1
  and pass2 = SPECL [`a:int32`; `zetas:int32`;
                     `\n. rv32_mlkem_ntt_l1 x (n MOD 32) (n DIV 32)`; `pc:num`]
                pass2 in
  let tbl = rv32_ntt_table in
  ENSURES_SEQUENCE_TAC (pcplus p.p1_head) (rv32_mid tbl setup) THEN CONJ_TAC THENL
   [RV32_PIECE_TAC ~table:tbl setup; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (pcplus (rv32_p2_head p)) (rv32_mid tbl pass1) THEN
  CONJ_TAC THENL
   [RV32_PIECE_TAC ~table:tbl pass1;
    RV32_PIECE_TAC ~posttac:RV32_NTT_FINAL_TAC pass2];;

(* All section theorems of one variant, in dependency order. *)
let rv32_ntt_prove_all p =
  let pv g t = prove(g, t) in
  let setup = pv (rv32_ntt_setup_goal p) (rv32_ntt_setup_tac p) in
  let body1 = pv (rv32_ntt_pass1_body_goal p) (rv32_ntt_pass1_body_tac p) in
  let back1 = pv (rv32_ntt_pass1_backedge_goal p) (rv32_ntt_pass1_backedge_tac p) in
  let exit1 = pv (rv32_ntt_pass1_exit_goal p) (rv32_ntt_pass1_exit_tac p) in
  let loop1 = pv (rv32_ntt_pass1_loop_goal p)
                 (rv32_ntt_pass1_loop_tac p body1 back1 exit1) in
  let group jj =
    let g = pv (rv32_ntt_pass2_group_goal p jj) (rv32_ntt_pass2_group_tac p jj) in
    pv (rv32_ntt_pass2_groupw_goal p jj) (rv32_ntt_pass2_groupw_tac g) in
  let gw0 = group 0 in
  let gw1 = group 1 in
  let tail = pv (rv32_ntt_pass2_tail_goal p) (rv32_ntt_pass2_tail_tac p) in
  let body2 = pv (rv32_ntt_pass2_body_goal p) (rv32_ntt_pass2_body_tac p gw0 gw1 tail) in
  let back2 = pv (rv32_ntt_pass2_backedge_goal p) (rv32_ntt_pass2_backedge_tac p) in
  let exit2 = pv (rv32_ntt_pass2_exit_goal p) (rv32_ntt_pass2_exit_tac p) in
  let loop2 = pv (rv32_ntt_pass2_loop_goal p)
                 (rv32_ntt_pass2_loop_tac p body2 back2 exit2) in
  pv (rv32_ntt_core_goal p) (rv32_ntt_core_tac p setup loop1 loop2);;
