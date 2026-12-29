(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Common definitions and tactics for the RV32 ML-KEM NTT proofs.           *)
(* ========================================================================= *)

(* The forward and inverse NTT proofs split each transform into its two
   loops and prove every loop body once with a symbolic iteration index.
   This file provides the parts that do not depend on the transform:

   - reading the zeta table through one `wordlist_from_memory` assertion,
     and carrying that assertion across code that only writes the
     coefficients (`RV32_MLKEM_TABLE_INVARIANT_TAC`);
   - separation of the coefficient slots used by the two loops;
   - reading an unchanged coefficient back through the stores of one loop
     body (`RV32_NTT_UNCHANGED_CHAIN_TAC`);
   - joining section theorems whose assertions differ only in how they are
     stated (`RV32_PIECE_TAC`). *)

needs "s2n_bignum/riscv/proofs/base.ml";;
needs "mlkem_native/riscv32/proofs/mlkem_specs_aux.ml";;
needs "mlkem_native/riscv32/proofs/mlkem_rv32_zetas_table.ml";;

(* ------------------------------------------------------------------------- *)
(* The zeta table.                                                           *)
(* ------------------------------------------------------------------------- *)

let RV32_MLKEM_NTT_ZETAS_LENGTH = prove
 (`LENGTH rv32_mlkem_ntt_zetas = 127`,
  REWRITE_TAC[rv32_mlkem_ntt_zetas; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let RV32_WORDLIST_FROM_MEMORY_EL = prove
 (`!a:int32. !n i. !s:riscvstate.
      i < n
      ==> EL i (wordlist_from_memory(a,n) s:int32 list) =
          read (memory :> bytes32(word_add a (word(4 * i)))) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC
   (SPECL [`a:int32`; `n:num`; `i:num`; `s:riscvstate`]
     (INST_TYPE [`:4`,`:N`] EL_WORDLIST_FROM_MEMORY)) THEN
  ASM_REWRITE_TAC[BYTES32_WBYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
  DISCH_THEN ACCEPT_TAC);;

let RV32_WORDLIST_TABLE_READ = prove
 (`!zetas:int32. !l:int list. !s:riscvstate. !i.
      wordlist_from_memory(zetas,LENGTH l) s:int32 list = MAP iword l /\
      i < LENGTH l
      ==> read (memory :> bytes32(word_add zetas (word(4 * i)))) s =
          iword(EL i l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`zetas:int32`; `LENGTH(l:int list)`; `i:num`; `s:riscvstate`]
           RV32_WORDLIST_FROM_MEMORY_EL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[EL_MAP]);;

let RV32_WORDLIST_TABLE_INTRO = prove
 (`!zetas:int32. !l:int list. !s:riscvstate.
      (!i. i < LENGTH l
           ==> read (memory :> bytes32 (word_add zetas (word(4 * i)))) s =
               iword(EL i l))
      ==> wordlist_from_memory(zetas,LENGTH l) s:int32 list = MAP iword l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIST_EQ] THEN
  REWRITE_TAC[LENGTH_WORDLIST_FROM_MEMORY; LENGTH_MAP] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RV32_WORDLIST_FROM_MEMORY_EL; EL_MAP]);;

(* The table assertion at state `s` for the table `l` of 127 words. *)
let rv32_table_term l s =
  subst [s,`s:riscvstate`; l,`l:int list`]
   `wordlist_from_memory(zetas:int32,127) s:int32 list = MAP iword l`;;

(* Prove that a frame relation preserves the 508-byte table. *)
let RV32_MLKEM_TABLE_PRESERVES_TAC =
  let table = `memory :> bytes(zetas:int32,508)` in
  let rec preserves_tac gl =
    (REPEAT STRIP_TAC THEN
     W(fun (asl,w) ->
       let kind,args =
         tryfind
          (fun (_,th) ->
            let head,args = strip_comb(concl th) in
            let name = fst(dest_const head) in
            if name = ",," || name = "MAYCHANGE"
            then name,args
            else failwith "not a frame relation")
          asl in
       if kind = ",," then
         let r = List.nth args 0 and t = List.nth args 1 in
         MATCH_MP_TAC (ISPECL [table; r; t] SEQ_PRESERVES_COMPONENT) THEN
         ASM_REWRITE_TAC[] THEN
         CONJ_TAC THENL [preserves_tac; preserves_tac]
       else
         let cs = List.nth args 0 in
         MATCH_MP_TAC
          (ISPECL [table; cs] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT) THEN
         ASM_REWRITE_TAC[ALL] THEN
         REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC)) gl in
  preserves_tac;;

(* Reduce `ensures (\s. P s /\ W s) (\s. Q s /\ W s) C` to `ensures P Q C`,
   where W is the table assertion and C writes only the coefficients. *)
let RV32_MLKEM_TABLE_INVARIANT_TAC =
  MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:riscvstate`; `s':riscvstate`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
    REWRITE_TAC[wordlist_from_memory] THEN AP_TERM_TAC THEN
    REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    RV32_MLKEM_TABLE_PRESERVES_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Coefficient slots.                                                        *)
(* ------------------------------------------------------------------------- *)

let rv32_lt_th m n = EQT_ELIM(NUM_REDUCE_CONV
   (mk_binop `(<):num->num->bool` (mk_small_numeral m) (mk_small_numeral n)));;

(* The first loop accesses the coefficients `j + 32 * r` for r < 8. *)

let RV32_NTT_PASS1_COEFFICIENT_ORTHOGONAL = prove
 (`!a:int32 i j r q.
      i < 32 /\ j < 32 /\ r < 8 /\ q < 8 /\ ~(j = i /\ r = q)
      ==> orthogonal_components
           ((memory :> bytes16 (word_add a (word(2 * (j + 32 * r)))))
            : (riscvstate,int16)component)
           (memory :> bytes16 (word_add a (word(2 * (i + 32 * q)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add (a:int32) (word(2 * (j + 32 * r))),2)
                   (word_add a (word(2 * (i + 32 * q))),2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[nonoverlapping] THEN
    MATCH_MP_TAC NONOVERLAPPING_MODULO_OFFSET_BOTH THEN
    REWRITE_TAC[DIMINDEX_32] THEN
    ASM_CASES_TAC `r:num = q` THENL
     [SUBGOAL_THEN `j:num < i \/ i < j` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_ARITH_TAC; ASM_ARITH_TAC];
      SUBGOAL_THEN `r:num < q \/ q < r` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_ARITH_TAC; ASM_ARITH_TAC]];
    ORTHOGONAL_COMPONENTS_TAC]);;

(* The second loop accesses the coefficients `32 * b + j + 2 * i` for
   j < 2 and i < 16. *)

let RV32_NTT_PASS2_INDEX_INJ = prove
 (`!b j i c k q.
      j < 2 /\ i < 16 /\ k < 2 /\ q < 16 /\
      32 * b + j + 2 * i = 32 * c + k + 2 * q
      ==> b = c /\ j = k /\ i = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `b:num = c` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(b < c) /\ ~(c < b) ==> b:num = c`) THEN
    CONJ_TAC THEN STRIP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `j:num = k` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `\x. x MOD 2`) THEN
    REWRITE_TAC[ARITH_RULE `32 * c + j + 2 * i = (16 * c + i) * 2 + j`] THEN
    REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT];
    ASM_ARITH_TAC]);;

let RV32_NTT_PASS2_COEFFICIENT_ORTHOGONAL = prove
 (`!a:int32 b j i c k q.
      b < 8 /\ j < 2 /\ i < 16 /\ c < 8 /\ k < 2 /\ q < 16 /\
      ~(b = c /\ j = k)
      ==> orthogonal_components
           ((memory :> bytes16 (word_add a (word(2 * (32 * b + j + 2 * i)))))
            : (riscvstate,int16)component)
           (memory :> bytes16 (word_add a (word(2 * (32 * c + k + 2 * q)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(32 * b + j + 2 * i = 32 * c + k + 2 * q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RV32_NTT_PASS2_INDEX_INJ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add (a:int32) (word(2 * (32 * b + j + 2 * i))),2)
                   (word_add a (word(2 * (32 * c + k + 2 * q))),2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[nonoverlapping] THEN
    MATCH_MP_TAC NONOVERLAPPING_MODULO_OFFSET_BOTH THEN
    REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
    ORTHOGONAL_COMPONENTS_TAC]);;

(* Normalize the address of a first-loop slot to the simulator's form
   `2 * i + 64 * r`. *)
let RV32_NTT_PASS1_ADDR_CONV =
  REWRITE_CONV[LEFT_ADD_DISTRIB; ADD_CLAUSES; MULT_CLAUSES] THENC
  DEPTH_CONV NUM_MULT_CONV;;

(* Normalize the address of a second-loop slot `2 * (32 * b + n)` to the
   simulator's form `64 * b + 2 * n`. *)
let RV32_NTT_PASS2_ADDR_CONV =
  let pat = `memory :> bytes16 (word_add a (word t))` in
  let conv = REWRITE_CONV[LEFT_ADD_DISTRIB; MULT_ASSOC] THENC NUM_REDUCE_CONV THENC
             REWRITE_CONV[ADD_CLAUSES] in
  fun tm -> if can (term_match [] pat) tm
            then RAND_CONV(RAND_CONV(RAND_CONV conv)) tm
            else failwith "RV32_NTT_PASS2_ADDR_CONV";;

(* Bring the value a body stores into the form `plantard c a`. *)
let RV32_PLANTARD_FOLD_TAC = REWRITE_TAC[GSYM PLANTARD_EXPANDED];;

(* ------------------------------------------------------------------------- *)
(* Reading coefficients after the stores of a loop body.                     *)
(* ------------------------------------------------------------------------- *)

let RV32_NTT_READ_OVER_WRITES_TAC =
  let tac_orth = (MATCH_MP_TAC o prove)
   (`orthogonal_components c d /\
     read c s' = read c s
     ==> read c (write d y s') = read c s`,
    MESON_TAC[orthogonal_components]) in
  let rec tac g =
   (REFL_TAC ORELSE
    (tac_orth THEN CONJ_TAC THENL
      [FIRST
        [ASM_REWRITE_TAC[] THEN NO_TAC;
         ORTHOGONAL_COMPONENTS_TAC];
       tac])) g in
  tac;;

(* For a coefficient that the body does not write, step back through the
   stores labelled "store0".."store<n-1>" one at a time to the state before
   the first store, and use the memory invariant labelled "prestore_memory"
   there. Substituting all states at once would duplicate each earlier
   state once per register and memory read it contains. *)
let RV32_NTT_UNCHANGED_CHAIN_TAC n nload =
  let st k = mk_var("s" ^ string_of_int k,`:riscvstate`) in
  let rec go k =
    if k = 0 then REFL_TAC else
    W(fun (asl,w) -> let l,_ = dest_eq w in
      TRANS_TAC EQ_TRANS (mk_comb(rator l, st(nload + k - 1)))) THEN
    CONJ_TAC THENL
     [USE_THEN ("store" ^ string_of_int(k - 1))
        (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
      RV32_NTT_READ_OVER_WRITES_TAC;
      go (k - 1)] in
  W(fun (asl,w) -> let l,_ = dest_eq w in
    TRANS_TAC EQ_TRANS (mk_comb(rator l, st nload))) THEN
  CONJ_TAC THENL
   [go n;
    USE_THEN "prestore_memory" (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[])];;

(* After the last store of a body at state `sfin`, keep only what the
   coefficient invariant needs: the store theorems, the invariant before the
   stores, the simulator's reads of the stored slots at `sfin`, and the
   facts `keep`. *)
let RV32_NTT_STORED_CONTEXT_TAC sfin keep =
  W(fun (asl,_) ->
    let labelled = filter (fun (l,_) ->
        l = "prestore_memory" ||
        (String.length l > 5 && String.sub l 0 5 = "store")) asl in
    let reads = setify (map concl (filter (fun th ->
        let c = concl th in
        is_eq c && can (term_match [] `read (memory :> bytes16 x) s`) (lhand c) &&
        rand(lhand c) = sfin) (map snd asl))) in
    let reads = map (fun c -> find (fun th -> concl th = c) (map snd asl)) reads in
    let kept = map (fun t -> find (fun th -> concl th = t) (map snd asl)) keep in
    POP_ASSUM_LIST(K ALL_TAC) THEN MAP_EVERY ASSUME_TAC kept THEN
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th) labelled THEN
    MAP_EVERY (fun th -> LABEL_TAC "stored" th) reads);;

(* Rewrite the coefficient read on the left of the goal with the value the
   simulator recorded for that slot. *)
let RV32_NTT_STORED_VALUE_TAC =
  W(fun (asl,w) -> let l = lhand w in
    FIRST_ASSUM(fun th -> if lhand(concl th) = l
                          then GEN_REWRITE_TAC LAND_CONV [th] else NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* Joining section theorems.                                                 *)
(* ------------------------------------------------------------------------- *)

(* Prove a coefficient invariant from one with the same reads, where the
   conditions selecting the updated slots are equivalent arithmetically. *)
let RV32_INV_TAC (asl,w) =
  let vs,_ = strip_forall w in
  (MAP_EVERY X_GEN_TAC vs THEN STRIP_TAC THEN
   FIRST_X_ASSUM(fun th ->
     let c = concl th in
     if is_forall c && length(fst(strip_forall c)) = length vs
     then MP_TAC(SPECL vs th) else NO_TAC) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
   (REFL_TAC ORELSE
    (AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC))) (asl,w);;

let RV32_WORD_ADDR_TAC =
  W(fun (_,w) -> if is_forall w then NO_TAC else
    CONV_TAC WORD_RULE ORELSE
    (REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
     AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC));;

(* Tactics that finish one conjunct of an implication between assertions;
   the transform proofs add the ones that change the coefficient layout. *)
let rv32_implies_tacs = ref [RV32_INV_TAC; RV32_WORD_ADDR_TAC];;

let RV32_IMPLIES_TAC =
  GEN_TAC THEN BETA_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN
  REPEAT CONJ_TAC THEN
  W(fun _ -> FIRST (FIRST_ASSUM ACCEPT_TAC :: !rv32_implies_tacs));;

let rv32_ens th =
  let tm = concl th in if is_imp tm then rand tm else tm;;

(* Use a section theorem `th` for a goal with the same addresses, a frame
   containing that of `th`, and assertions that imply and are implied by
   those of `th`. With `table`, carry the table assertion for `l` across
   the section. *)
let RV32_PIECE_TAC ?table ?(posttac=RV32_IMPLIES_TAC) th =
  let tm = rv32_ens th in
  let p = rand(rator(rator tm)) and q = rand(rator tm) and c = rand tm in
  let addw f =
    match table with
      None -> f
    | Some l -> let s,b = dest_abs f in mk_abs(s, mk_conj(b, rv32_table_term l s)) in
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC c THEN
  CONJ_TAC THENL [SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  MAP_EVERY EXISTS_TAC [addw p; addw q] THEN
  REPEAT CONJ_TAC THENL
   [RV32_IMPLIES_TAC; posttac;
    (if table = None then ALL_TAC else RV32_MLKEM_TABLE_INVARIANT_TAC) THEN
    (if is_imp(concl th) then MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]
     else ACCEPT_TAC th)];;

(* The assertion at the address where a section ends: its postcondition
   without the code and PC conjuncts, plus the table assertion for `l`. *)
let rv32_mid l th =
  let s,b = dest_abs(rand(rator(rv32_ens th))) in
  let cs = tl(tl(conjuncts b)) in
  let w = rv32_table_term l s in
  let cs = filter (fun t -> t <> w) cs in
  mk_abs(s, list_mk_conj(cs @ [w]));;
