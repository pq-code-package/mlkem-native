(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Uniform rejection sampling for ML-KEM, filtering packed numbers < q.      *)
(* ========================================================================= *)

(* This file proves that the RV32 routine writes the first (at most 256)
   elements of REJ_SAMPLE inlist to r and returns their number.
   `MLKEM_REJ_UNIFORM_SUBROUTINE_CORRECT` states this for a call of the
   routine, and `MLKEM_REJ_UNIFORM_SUBROUTINE_MEMSAFE` proves that the call
   reads only buf and writes only r. There is no constant-time theorem: the
   input is public, and the control flow depends on it.

   One precondition goes beyond the C contract in arith_native_rv32im.h:
   r is 2-byte and buf 4-byte aligned, since the routine uses halfword
   stores and word loads. r is an int16_t array, and the C wrapper falls
   back for unaligned buf. *)

needs "s2n_bignum/riscv/proofs/base.ml";;

(**** print_literal_from_elf
 "riscv32/mlkem/mlkem_rej_uniform_rv32im_asm.o";;
 ****)

let mlkem_rej_uniform_mc = define_assert_from_elf
  "mlkem_rej_uniform_mc"
  "riscv32/mlkem/mlkem_rej_uniform_rv32im_asm.o"
(*** BYTECODE START ***)
[
  0x000012b7;       (* riscv_LUI T0 (word 4096) *)
  0xd0128293;       (* riscv_ADDI T0 T0 (word 4294966529) *)
  0x00001337;       (* riscv_LUI T1 (word 4096) *)
  0xfff30313;       (* riscv_ADDI T1 T1 (word 4294967295) *)
  0x00050693;       (* riscv_ADDI A3 A0 (word 0) *)
  0x20050793;       (* riscv_ADDI A5 A0 (word 512) *)
  0x00c58833;       (* riscv_ADD A6 A1 A2 *)
  0x17400e13;       (* riscv_ADDI T3 ZERO (word 372) *)
  0x00060e93;       (* riscv_ADDI T4 A2 (word 0) *)
  0x00ce7463;       (* riscv_BGEU T3 A2 (word 8) *)
  0x000e0e93;       (* riscv_ADDI T4 T3 (word 0) *)
  0x01d58733;       (* riscv_ADD A4 A1 T4 *)
  0x0005ae03;       (* riscv_LW T3 A1 (word 0) *)
  0x0045ae83;       (* riscv_LW T4 A1 (word 4) *)
  0x0085af03;       (* riscv_LW T5 A1 (word 8) *)
  0x00c58593;       (* riscv_ADDI A1 A1 (word 12) *)
  0x006e7fb3;       (* riscv_AND T6 T3 T1 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x00ce5f93;       (* riscv_SRLI T6 T3 12 *)
  0x006fffb3;       (* riscv_AND T6 T6 T1 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x018e5f93;       (* riscv_SRLI T6 T3 24 *)
  0x008e9893;       (* riscv_SLLI A7 T4 8 *)
  0x011f8fb3;       (* riscv_ADD T6 T6 A7 *)
  0x006fffb3;       (* riscv_AND T6 T6 T1 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x004edf93;       (* riscv_SRLI T6 T4 4 *)
  0x006fffb3;       (* riscv_AND T6 T6 T1 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x010edf93;       (* riscv_SRLI T6 T4 16 *)
  0x006fffb3;       (* riscv_AND T6 T6 T1 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x01cedf93;       (* riscv_SRLI T6 T4 28 *)
  0x004f1893;       (* riscv_SLLI A7 T5 4 *)
  0x011f8fb3;       (* riscv_ADD T6 T6 A7 *)
  0x006fffb3;       (* riscv_AND T6 T6 T1 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x008f5f93;       (* riscv_SRLI T6 T5 8 *)
  0x006fffb3;       (* riscv_AND T6 T6 T1 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x014f5f93;       (* riscv_SRLI T6 T5 20 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0xf2e594e3;       (* riscv_BNE A1 A4 (word 4294967080) *)
  0x11058063;       (* riscv_BEQ A1 A6 (word 256) *)
  0x0005ae03;       (* riscv_LW T3 A1 (word 0) *)
  0x0045ae83;       (* riscv_LW T4 A1 (word 4) *)
  0x0085af03;       (* riscv_LW T5 A1 (word 8) *)
  0x00c58593;       (* riscv_ADDI A1 A1 (word 12) *)
  0x006e7fb3;       (* riscv_AND T6 T3 T1 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x0cf68c63;       (* riscv_BEQ A3 A5 (word 216) *)
  0x00ce5f93;       (* riscv_SRLI T6 T3 12 *)
  0x006fffb3;       (* riscv_AND T6 T6 T1 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x0af68e63;       (* riscv_BEQ A3 A5 (word 188) *)
  0x018e5f93;       (* riscv_SRLI T6 T3 24 *)
  0x008e9893;       (* riscv_SLLI A7 T4 8 *)
  0x011f8fb3;       (* riscv_ADD T6 T6 A7 *)
  0x006fffb3;       (* riscv_AND T6 T6 T1 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x08f68c63;       (* riscv_BEQ A3 A5 (word 152) *)
  0x004edf93;       (* riscv_SRLI T6 T4 4 *)
  0x006fffb3;       (* riscv_AND T6 T6 T1 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x06f68e63;       (* riscv_BEQ A3 A5 (word 124) *)
  0x010edf93;       (* riscv_SRLI T6 T4 16 *)
  0x006fffb3;       (* riscv_AND T6 T6 T1 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x06f68063;       (* riscv_BEQ A3 A5 (word 96) *)
  0x01cedf93;       (* riscv_SRLI T6 T4 28 *)
  0x004f1893;       (* riscv_SLLI A7 T5 4 *)
  0x011f8fb3;       (* riscv_ADD T6 T6 A7 *)
  0x006fffb3;       (* riscv_AND T6 T6 T1 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x02f68e63;       (* riscv_BEQ A3 A5 (word 60) *)
  0x008f5f93;       (* riscv_SRLI T6 T5 8 *)
  0x006fffb3;       (* riscv_AND T6 T6 T1 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x02f68063;       (* riscv_BEQ A3 A5 (word 32) *)
  0x014f5f93;       (* riscv_SRLI T6 T5 20 *)
  0x005fb8b3;       (* riscv_SLTU A7 T6 T0 *)
  0x01f69023;       (* riscv_SH T6 A3 (word 0) *)
  0x00189893;       (* riscv_SLLI A7 A7 1 *)
  0x011686b3;       (* riscv_ADD A3 A3 A7 *)
  0x00f68463;       (* riscv_BEQ A3 A5 (word 8) *)
  0xf10594e3;       (* riscv_BNE A1 A6 (word 4294967048) *)
  0x40a68533;       (* riscv_SUB A0 A3 A0 *)
  0x00155513;       (* riscv_SRLI A0 A0 1 *)
  0x00008067       (* riscv_JALR ZERO RA (word 0) *)
];;
(*** BYTECODE END ***)

let MLKEM_REJ_UNIFORM_EXEC = RISCV_MK_EXEC_RULE mlkem_rej_uniform_mc;;

let LENGTH_MLKEM_REJ_UNIFORM_MC =
  REWRITE_CONV[mlkem_rej_uniform_mc] `LENGTH mlkem_rej_uniform_mc`
  |> CONV_RULE (RAND_CONV LENGTH_CONV);;

needs "mlkem_native/riscv32/proofs/mlkem_specs_aux.ml";;
needs "s2n_bignum/riscv/proofs/consttime.ml";;

(* ------------------------------------------------------------------------- *)
(* Specification, as in the AArch64 and x86_64 proofs.                       *)
(* ------------------------------------------------------------------------- *)

let LENGTH_FILTER = prove
 (`!P l:A list. LENGTH(FILTER P l) <= LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[FILTER; LE_REFL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC);;

let REJ_SAMPLE = define
 `REJ_SAMPLE l = FILTER (\x. val x < 3329) (MAP (word_zx:12 word->int16) l)`;;

let REJ_SAMPLE_EMPTY = prove
 (`REJ_SAMPLE [] = []`,
  REWRITE_TAC[REJ_SAMPLE; FILTER; MAP]);;

let REJ_SAMPLE_APPEND = prove
 (`!l1 l2. REJ_SAMPLE(APPEND l1 l2) =
           APPEND (REJ_SAMPLE l1) (REJ_SAMPLE l2)`,
  REWRITE_TAC[REJ_SAMPLE; MAP_APPEND; FILTER_APPEND]);;

(* ------------------------------------------------------------------------- *)
(* Memory-safety tactics.                                                    *)
(* ------------------------------------------------------------------------- *)

(* Discharge `?e2. read events s = APPEND e2 e /\ memaccess_inbounds ...`
   after symbolic simulation. MEMSAFE_ARITH_TAC filters the assumptions to
   the numeric ones before calling the arithmetic decision procedure. *)
let (MEMSAFE_ARITH_TAC:tactic) =
  let numty = `:num` in
  let is_num_relop tm =
    exists (fun op -> is_binary op tm &&
                      (let x,_ = dest_binary op tm in type_of x = numty))
           ["=";"<";"<=";">";">="]
  and avoiders = ["lowdigits"; "highdigits"; "bigdigit";
                  "read"; "write"; "word"] in
  let avoiderp tm =
    match tm with Const(n,_) -> mem n avoiders | _ -> false in
  let filtered tm =
    (is_num_relop tm || (is_neg tm && is_num_relop (dest_neg tm))) &&
    not(can (find_term avoiderp) tm) in
  let tweak = GEN_REWRITE_RULE TRY_CONV [ARITH_RULE `~(n = 0) <=> 1 <= n`] in
  W(fun (asl,w) ->
    let asl' = filter (fun (_,th) -> filtered(concl th)) asl in
    MAP_EVERY (MP_TAC o tweak o snd) asl' THEN CONV_TAC ARITH_RULE);;

let CONTAINED_ASM_TAC =
  GEN_REWRITE_TAC I [GSYM CONTAINED_MODULO_MOD2] THEN
  GEN_REWRITE_TAC (BINOP_CONV o LAND_CONV o LAND_CONV o TOP_DEPTH_CONV)
   [VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC(BINOP_CONV(LAND_CONV MOD_DOWN_CONV)) THEN
  GEN_REWRITE_TAC I [CONTAINED_MODULO_MOD2] THEN
  ((GEN_REWRITE_TAC I [CONTAINED_MODULO_REFL] THEN
    MEMSAFE_ARITH_TAC) ORELSE
   (MATCH_MP_TAC CONTAINED_MODULO_OFFSET_SIMPLE THEN
    MEMSAFE_ARITH_TAC) ORELSE
   (MATCH_MP_TAC CONTAINED_MODULO_SIMPLE THEN MEMSAFE_ARITH_TAC));;

let DISCHARGE_MEMSAFE_ASM_TAC:tactic =
  SAFE_META_EXISTS_TAC allowed_vars_e THEN
  CONJ_TAC THENL [ EXISTS_E2_TAC allowed_vars_e; ALL_TAC ] THEN
  REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[memaccess_inbounds_def; DIMINDEX_32; ALL; EX; FST; SND] THEN
    REPEAT CONJ_TAC THEN
    TRY(REPEAT ((DISJ1_TAC THEN CONTAINED_ASM_TAC) ORELSE DISJ2_TAC ORELSE
                CONTAINED_ASM_TAC) THEN NO_TAC);
    REWRITE_TAC[APPEND; APPEND_NIL] THEN
    FIRST_ASSUM ACCEPT_TAC];;

(* Proof outline:

   The kernel reads the input in groups of 12 bytes, i.e. eight 12-bit
   candidates. `rej_uniform_prefix ... g` states that the first g groups
   have been consumed and that their accepted prefix sits at the start of the
   output. The main loop (0x30..0x108) consumes the first MIN buflen 372 / 12
   groups, at most 31, so its stores stay within the first 496 bytes of the
   output. It stores every candidate and advances the output pointer only
   for accepted ones. The tail loop (0x110..0x208) does the same but leaves
   as soon as the output is full. Both end at 0x20c, which returns the
   number of coefficients written. All loop tests compare pointers for
   equality, so no address computation needs to stay below 2^32. *)

let rej_uniform_prefix = new_definition
 `rej_uniform_prefix res buf buflen (inlist:(12 word)list) e g s <=>
    let outlist = REJ_SAMPLE (SUB_LIST (0,8 * g) inlist) in
    let outlen = LENGTH outlist in
    read (memory :> bytes (buf,buflen)) s = num_of_wordlist inlist /\
    read A0 s = res /\
    read T0 s = word 3329 /\ read T1 s = word 4095 /\
    read A1 s = word_add buf (word (12 * g)) /\
    read A3 s = word_add res (word (2 * outlen)) /\
    read A4 s = word_add buf (word (MIN buflen 372)) /\
    read A5 s = word_add res (word 512) /\
    read A6 s = word_add buf (word buflen) /\
    read (memory :> bytes (res,2 * outlen)) s = num_of_wordlist outlist /\
    (?e2. read events s = APPEND e2 e /\
          memaccess_inbounds e2 [buf,buflen; res,512] [res,512])`;;

let REJ_UNIFORM_LENGTH_STEP = prove
 (`!inlist:(12 word)list. !n k.
     LENGTH(REJ_SAMPLE(SUB_LIST(0,n+k) inlist)) <=
     LENGTH(REJ_SAMPLE(SUB_LIST(0,n) inlist)) + k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUB_LIST_SPLIT; REJ_SAMPLE_APPEND;
    ADD_CLAUSES; LENGTH_APPEND; LE_ADD_LCANCEL] THEN
  REWRITE_TAC[REJ_SAMPLE] THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `LENGTH(MAP (word_zx:12 word->int16)
    (SUB_LIST(n,k) inlist))` THEN REWRITE_TAC[LENGTH_FILTER; LENGTH_MAP;
    LENGTH_SUB_LIST] THEN ARITH_TAC);;

let MLKEM_REJ_UNIFORM_INIT = prove
 (`!res buf buflen (inlist:(12 word)list) pc e.
     buflen < 2 EXP 32
     ==> ensures riscv
       (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
            read PC s = word pc /\ C_ARGUMENTS [res;buf;word buflen] s /\
            read (memory :> bytes (buf,buflen)) s = num_of_wordlist inlist /\
            read events s = e)
       (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
            read PC s = word (pc + 0x30) /\
            rej_uniform_prefix res buf buflen inlist e 0 s)
       (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6; A7;
                   T0; T1; T2; T3; T4; T5; T6] ,,
            MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes (res,512)])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rej_uniform_prefix;
    C_ARGUMENTS] THEN
  ENSURES_INIT_TAC "s0" THEN
  RISCV_STEPS_TAC MLKEM_REJ_UNIFORM_EXEC (1--10) THEN
  SUBGOAL_THEN `val(word buflen:int32) = buflen` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN ASM_REWRITE_TAC[DIMINDEX_32]; ALL_TAC] THEN
  let s10_rewrite ths =
    RULE_ASSUM_TAC(fun th ->
      if vfree_in `s10:riscvstate` (concl th)
      then REWRITE_RULE (GE::ASSUME `val(word buflen:int32) = buflen`::ths) th
      else th) in
  ASM_CASES_TAC `buflen <= 372` THENL
   [s10_rewrite [ASSUME `buflen <= 372`] THEN
    RISCV_STEPS_TAC MLKEM_REJ_UNIFORM_EXEC [11];
    s10_rewrite [ASSUME `~(buflen <= 372)`] THEN
    RISCV_STEPS_TAC MLKEM_REJ_UNIFORM_EXEC (11--12)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MIN] THEN
  REWRITE_TAC[MULT_CLAUSES; SUB_LIST_CLAUSES; REJ_SAMPLE_EMPTY] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[LENGTH] THEN
  REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; READ_COMPONENT_COMPOSE;
    READ_BYTES_TRIVIAL; num_of_wordlist] THEN
  W(fun (_,w) ->
    let x = rand(rator(lhand(lhand(snd(dest_exists w))))) in
    EXISTS_TAC(mk_list([x],type_of x))) THEN
  REWRITE_TAC[APPEND; memaccess_inbounds_def; ALL; EX; FST; SND]);;

(* Building blocks for one 12-byte group. *)

let ALIGNED4_ADD = prove
 (`!(x:int32) k. aligned 4 x ==> aligned 4 (word_add x (word (4 * k)))`,
  SIMP_TAC[ALIGNED_WORD_ADD_EQ; ALIGNED_WORD; DIMINDEX_32] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIVIDES_CONV) THEN
  SIMP_TAC[MOD_MULT; ARITH_EQ]);;

let ALIGNED2_ADD = prove
 (`!(x:int32) k. aligned 2 x ==> aligned 2 (word_add x (word (2 * k)))`,
  SIMP_TAC[ALIGNED_WORD_ADD_EQ; ALIGNED_WORD; DIMINDEX_32] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIVIDES_CONV) THEN
  SIMP_TAC[MOD_MULT; ARITH_EQ]);;

let REJ_UNIFORM_MEM_STEP = prove
 (`!(res:int32) (L:int16 list) (c:int16) (s:riscvstate).
     read (memory :> bytes (res,2 * LENGTH L)) s = num_of_wordlist L /\
     read (memory :> bytes16 (word_add res (word (2 * LENGTH L)))) s = c
     ==> read (memory :> bytes (res,2 * LENGTH (APPEND L
                (if val c < 3329 then [c] else [])))) s =
         num_of_wordlist (APPEND L (if val c < 3329 then [c] else []))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[APPEND_NIL] THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH; NUM_OF_WORDLIST_APPEND;
              NUM_OF_WORDLIST_SING; DIMINDEX_16] THEN
  REWRITE_TAC[ARITH_RULE `2 * (n + SUC 0) = 2 * n + 2`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * 2 * n = 16 * n`; EQ_ADD_LCANCEL] THEN
  AP_TERM_TAC THEN EXPAND_TAC "c" THEN
  REWRITE_TAC[BYTES16_WBYTES; VAL_READ_WBYTES; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let DIMINDEX_12 = DIMINDEX_CONV `dimindex(:12)`;;
let DIMINDEX_96 = DIMINDEX_CONV `dimindex(:96)`;;

let READ_MEMORY_WORD_TRIPLE_SPLIT = prove
 (`!m (x:A word) s:S.
        read (m :> wbytes x) s :96 word =
        word_join (read (m :> bytes32 (word_add x (word 8))) s)
                  (word_join (read (m :> bytes32 (word_add x (word 4))) s)
                             (read (m :> bytes32 x) s):int64)`,
  REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_32; DIMINDEX_64; DIMINDEX_96;
           ARITH] THEN
  REWRITE_TAC[BYTES32_WBYTES] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; VAL_READ_WBYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `12 = 4 + 4 + 4`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE; WORD_ADD_ASSOC_CONSTS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let REJ_UNIFORM_ADD_OR = prove
 (`!w0 w1 w2:int32.
     word_add (word_ushr w0 24) (word_shl w1 8) =
     word_or (word_ushr w0 24) (word_shl w1 8) /\
     word_add (word_ushr w1 28) (word_shl w2 4) =
     word_or (word_ushr w1 28) (word_shl w2 4)`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC WORD_ADD_OR THEN
  CONV_TAC WORD_BLAST);;

(* The eight candidate computations of the kernel, as zero extensions of
   the 12-bit fields of the 96-bit group w2:w1:w0. *)

let REJ_UNIFORM_CANDIDATES = prove
 (`!w0 w1 w2:int32.
     let v:96 word = word_join w2 (word_join w1 w0:int64) in
     word_and w0 (word 4095) =
       word_zx (word_zx (word_subword v (0,12):12 word):int16) /\
     word_and (word_ushr w0 12) (word 4095) =
       word_zx (word_zx (word_subword v (12,12):12 word):int16) /\
     word_and (word_add (word_ushr w0 24) (word_shl w1 8)) (word 4095) =
       word_zx (word_zx (word_subword v (24,12):12 word):int16) /\
     word_and (word_ushr w1 4) (word 4095) =
       word_zx (word_zx (word_subword v (36,12):12 word):int16) /\
     word_and (word_ushr w1 16) (word 4095) =
       word_zx (word_zx (word_subword v (48,12):12 word):int16) /\
     word_and (word_add (word_ushr w1 28) (word_shl w2 4)) (word 4095) =
       word_zx (word_zx (word_subword v (60,12):12 word):int16) /\
     word_and (word_ushr w2 8) (word 4095) =
       word_zx (word_zx (word_subword v (72,12):12 word):int16) /\
     word_ushr w2 20 =
       word_zx (word_zx (word_subword v (84,12):12 word):int16)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[REJ_UNIFORM_ADD_OR] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

(* A candidate c is stored as a halfword and compared as a word. *)

let REJ_UNIFORM_ZX = prove
 (`!c:int16. val c < 4096
     ==> val(word_zx c:int32) = val c /\
         word_zx(word_zx c:int32):int16 = c`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `c:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
    ARITH_TAC;
    CONV_TAC WORD_BLAST]);;

let VAL_WORD_ZX_12_16 = prove
 (`!x:12 word. val(word_zx x:int16) < 4096`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16] THEN
  MP_TAC(ISPEC `x:12 word` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_12] THEN
  ARITH_TAC);;

let VAL_EL_MAP_ZX = prove
 (`!j (l:(12 word)list).
     j < LENGTH l ==> val(EL j (MAP (word_zx:12 word->int16) l)) < 4096`,
  SIMP_TAC[EL_MAP; VAL_WORD_ZX_12_16]);;

let REJ_UNIFORM_GROUP_EL = prove
 (`!buf buflen (inlist:(12 word)list) (s:riscvstate) g.
     buflen < 2 EXP 32 /\ 8 * buflen = 12 * LENGTH inlist /\
     12 * g + 12 <= buflen /\
     read (memory :> bytes (buf,buflen)) s = num_of_wordlist inlist
     ==> !j. j < 8
             ==> EL j (MAP (word_zx:12 word->int16)
                         (SUB_LIST(8 * g,8) inlist)) =
                 word_zx (word_subword
                   (read (memory :> wbytes (word_add buf (word (12 * g)))) s
                     :96 word) (12 * j,12):12 word)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
    `\x. x DIV 2 EXP (8 * 12 * g) MOD 2 EXP (8 * 12)`) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[READ_BYTES_MOD] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  SUBGOAL_THEN `8 * 12 * g = dimindex(:12) * 8 * g /\
                8 * 12 = dimindex(:12) * 8`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[DIMINDEX_12] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM NUM_OF_WORDLIST_SUB_LIST] THEN
  SUBGOAL_THEN `MIN (buflen - 12 * g) 12 = dimindex(:96) DIV 8`
  SUBST1_TAC THENL
   [REWRITE_TAC[DIMINDEX_96] THEN CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `12 * g + 12 <= buflen` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM VAL_READ_WBYTES] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `j < LENGTH(SUB_LIST(8 * g,8) (inlist:(12 word)list))`
  ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN
    MAP_EVERY UNDISCH_TAC [`j:num < 8`; `12 * g + 12 <= buflen`;
      `8 * buflen = 12 * LENGTH(inlist:(12 word)list)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[EL_MAP] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; DIMINDEX_12;
              ARITH_RULE `MIN 12 12 = 12`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `12 * j = dimindex(:12) * j /\ 12 = dimindex(:12)`
   (fun th -> ONCE_REWRITE_TAC[th]) THENL
   [REWRITE_TAC[DIMINDEX_12]; ALL_TAC] THEN
  REWRITE_TAC[NUM_OF_WORDLIST_EL] THEN ASM_REWRITE_TAC[]);;

let REJ_UNIFORM_OUT_STEP = prove
 (`!(res:int32) (L:int16 list) (c:int16).
     word_add (word_add res (word (2 * LENGTH L)))
              (word_shl (if val c < 3329 then word 1 else word 0) 1) =
     word_add res (word (2 * LENGTH (APPEND L
       (if val c < 3329 then [c] else []))))`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[APPEND_NIL; LENGTH_APPEND; LENGTH] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC WORD_RULE);;

let LIST_OF_LENGTH_8 = prove
 (`!l:A list. LENGTH l = 8
     ==> l = [EL 0 l; EL 1 l; EL 2 l; EL 3 l; EL 4 l; EL 5 l; EL 6 l; EL 7 l]`,
  GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[LIST_EQ] THEN
  ASM_REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/
                j = 4 \/ j = 5 \/ j = 6 \/ j = 7` MP_TAC THENL
   [UNDISCH_TAC `j < 8` THEN ARITH_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REFL_TAC]);;

let rej_uniform_step = new_definition
 `rej_uniform_step L (c:int16) =
    APPEND L (if val c < 3329 then [c] else [])`;;

let REJ_UNIFORM_GROUP_PREFIX = prove
 (`!(inlist:(12 word)list) g.
     8 * g + 8 <= LENGTH inlist
     ==> REJ_SAMPLE (SUB_LIST(0,8 * g + 8) inlist) =
         ITLIST (\j L. rej_uniform_step L
                  (EL j (MAP (word_zx:12 word->int16)
                             (SUB_LIST(8 * g,8) inlist))))
                [7; 6; 5; 4; 3; 2; 1; 0]
                (REJ_SAMPLE (SUB_LIST(0,8 * g) inlist))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ITLIST; rej_uniform_step] THEN
  REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES; REJ_SAMPLE_APPEND] THEN
  REWRITE_TAC[GSYM APPEND_ASSOC] THEN AP_TERM_TAC THEN
  MP_TAC(ISPEC `MAP (word_zx:12 word->int16)
                   (SUB_LIST(8 * g,8) inlist)` LIST_OF_LENGTH_8) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LENGTH_MAP; LENGTH_SUB_LIST] THEN
    UNDISCH_TAC `8 * g + 8 <= LENGTH(inlist:(12 word)list)` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REJ_SAMPLE] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THEN
  REWRITE_TAC[FILTER] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND; APPEND_NIL]));;

let REJ_UNIFORM_STEP_LENGTH = prove
 (`!L (c:int16). LENGTH (rej_uniform_step L c) <= LENGTH L + 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rej_uniform_step] THEN COND_CASES_TAC THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC);;

(* Rewrite only the assumptions about state sv. *)

let is_divides t =
  try fst(strip_comb t) = `(divides):num->num->bool` with Failure _ -> false;;

let STATE_REWRITE_TAC sv ths =
  RULE_ASSUM_TAC(fun a ->
    if vfree_in sv (concl a) then REWRITE_RULE ths a else a);;

(* Set up a pass over the group of candidates 8 * g .. 8 * g + 7:
   cur is the address of the group, w0, w1, w2 its three words, c0 .. c7
   the candidates, and L0 .. L8 the accepted prefixes before and after each
   candidate. The eight word expressions computed by the kernel are proved
   equal to the zero extensions of c0 .. c7. *)

let REJ_UNIFORM_GROUP_SETUP_TAC =
  let idx = ["0"; "1"; "2"; "3"; "4"; "5"; "6"; "7"] in
  let cand j =
    parse_term("c" ^ j ^ " = EL " ^ j ^
      " (MAP (word_zx:12 word->int16)" ^
      " (SUB_LIST(8 * g,8) (inlist:(12 word)list)))") in
  let lstep j =
    let k = string_of_int (int_of_string j + 1) in
    parse_term("L" ^ k ^ " = rej_uniform_step L" ^ j ^ " c" ^ j) in
  let el th j =
    GSYM(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (MP (SPEC j th)
          (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool` j `8`))))) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; LENGTH_MLKEM_REJ_UNIFORM_MC;
              rej_uniform_prefix] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `cur:int32 = word_add buf (word (12 * g))` THEN
  SUBGOAL_THEN `aligned 4 (cur:int32)` ASSUME_TAC THENL
   [EXPAND_TAC "cur" THEN REWRITE_TAC[ARITH_RULE `12 * g = 4 * 3 * g`] THEN
    MATCH_MP_TAC ALIGNED4_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `8 * g + 8 <= LENGTH(inlist:(12 word)list)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`12 * g + 12 <= buflen`;
      `8 * buflen = 12 * LENGTH(inlist:(12 word)list)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REJ_UNIFORM_GROUP_PREFIX) THEN
  REWRITE_TAC[ITLIST] THEN
  MAP_EVERY (ABBREV_TAC o cand) idx THEN
  ABBREV_TAC `L0 = REJ_SAMPLE (SUB_LIST(0,8 * g) inlist)` THEN
  MAP_EVERY (ABBREV_TAC o lstep) idx THEN DISCH_TAC THEN
  CONV_TAC(RATOR_CONV(LAND_CONV(TOP_DEPTH_CONV let_CONV))) THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * (g + 1) = 8 * g + 8`;
                  ARITH_RULE `12 * (g + 1) = 12 * g + 12`] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MAP_EVERY ABBREV_TAC
   [`w0 = read (memory :> bytes32 cur) s0`;
    `w1 = read (memory :> bytes32 (word_add cur (word 4))) s0`;
    `w2 = read (memory :> bytes32 (word_add cur (word 8))) s0`] THEN
  SUBGOAL_THEN
   `word_and (w0:int32) (word 4095) = word_zx (c0:int16) /\
    word_and (word_ushr w0 12) (word 4095) = word_zx (c1:int16) /\
    word_and (word_add (word_ushr w0 24) (word_shl (w1:int32) 8))
             (word 4095) = word_zx (c2:int16) /\
    word_and (word_ushr w1 4) (word 4095) = word_zx (c3:int16) /\
    word_and (word_ushr w1 16) (word 4095) = word_zx (c4:int16) /\
    word_and (word_add (word_ushr w1 28) (word_shl (w2:int32) 4))
             (word 4095) = word_zx (c5:int16) /\
    word_and (word_ushr w2 8) (word 4095) = word_zx (c6:int16) /\
    word_ushr w2 20 = word_zx (c7:int16)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`w0:int32`; `w1:int32`; `w2:int32`]
                 REJ_UNIFORM_CANDIDATES) THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `read (memory :> wbytes cur) s0:96 word =
      word_join (w2:int32) (word_join (w1:int32) (w0:int32):int64)`
     (fun th -> REWRITE_TAC[GSYM th]) THENL
     [ASM_REWRITE_TAC[READ_MEMORY_WORD_TRIPLE_SPLIT]; ALL_TAC] THEN
    MP_TAC(SPECL [`buf:int32`; `buflen:num`; `inlist:(12 word)list`;
                  `s0:riscvstate`; `g:num`] REJ_UNIFORM_GROUP_EL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC(map (el th) (map (fun j -> mk_small_numeral(int_of_string j))
                                   idx))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(c0:int16) < 4096 /\ val(c1:int16) < 4096 /\ val(c2:int16) < 4096 /\
    val(c3:int16) < 4096 /\ val(c4:int16) < 4096 /\ val(c5:int16) < 4096 /\
    val(c6:int16) < 4096 /\ val(c7:int16) < 4096`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c0"; "c1"; "c2"; "c3"; "c4"; "c5"; "c6"; "c7"] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC VAL_EL_MAP_ZX THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN
    UNDISCH_TAC `8 * g + 8 <= LENGTH(inlist:(12 word)list)` THEN ARITH_TAC;
    ALL_TAC];;

(* Execute one candidate of the group, from the computation of the
   candidate c to the update of the output pointer, and rewrite the result
   in terms of the next prefix lnext = rej_uniform_step lprev c. The
   assumption LENGTH lprev <= bound becomes LENGTH lnext <= bound + 1. *)

let REJ_UNIFORM_CAND_TAC lprev lnext c bound steps s =
  let sv = mk_var(s,`:riscvstate`) in
  let len l = mk_comb(`LENGTH:int16 list->num`,l) in
  let stepdef = mk_eq(list_mk_comb(`rej_uniform_step`,[lprev;c]),lnext) in
  let lenb = mk_binop `(<=):num->num->bool` (len lprev) bound in
  let zxc = mk_comb(`word_zx:int16->int32`,c) in
  let is_cand th =
    let t = concl th in is_eq t && rand t = zxc in
  let zxth = MP (SPEC c REJ_UNIFORM_ZX)
                (ASSUME(mk_binop `(<):num->num->bool`
                   (mk_comb(`val:int16->num`,c)) `4096`)) in
  SUBGOAL_THEN
   (subst [len lprev,`n:num`] `aligned 2 (word_add res (word (2 * n)):int32)`)
   ASSUME_TAC THENL [MATCH_MP_TAC ALIGNED2_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC]
     THEN
  RISCV_STEPS_TAC MLKEM_REJ_UNIFORM_EXEC steps THEN
  FIRST_ASSUM(fun th -> if is_cand th then STATE_REWRITE_TAC sv [th]
                        else NO_TAC) THEN
  STATE_REWRITE_TAC sv [zxth] THEN
  STATE_REWRITE_TAC sv [REJ_UNIFORM_OUT_STEP; GSYM rej_uniform_step] THEN
  STATE_REWRITE_TAC sv [ASSUME stepdef] THEN
  MP_TAC(SPECL [`res:int32`; lprev; c; sv] REJ_UNIFORM_MEM_STEP) THEN
  ASM_REWRITE_TAC[GSYM rej_uniform_step] THEN DISCH_TAC THEN
  MP_TAC(SPECL [lprev; c] REJ_UNIFORM_STEP_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(ASSUME lenb) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
    (ARITH_RULE `a <= b /\ c <= a + 1 ==> c <= b + 1`)) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV);;

(* One pass of the main loop consumes a whole group of eight candidates. *)

let MLKEM_REJ_UNIFORM_MAIN_GROUP = prove
 (`!res buf buflen (inlist:(12 word)list) pc e g.
     aligned 2 res /\ aligned 4 buf /\
     buflen < 2 EXP 32 /\ 8 * buflen = 12 * LENGTH inlist /\
     12 * g + 12 <= buflen /\
     LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * g) inlist)) <= 248 /\
     nonoverlapping (res,512) (word pc,LENGTH mlkem_rej_uniform_mc) /\
     nonoverlapping (res,512) (buf,buflen)
     ==> ensures riscv
           (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
                read PC s = word (pc + 0x30) /\
                rej_uniform_prefix res buf buflen inlist e g s)
           (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
                read PC s = word (pc + 0x108) /\
                rej_uniform_prefix res buf buflen inlist e (g + 1) s)
           (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6; A7;
                       T0; T1; T2; T3; T4; T5; T6] ,,
            MAYCHANGE [events] ,,
            MAYCHANGE [memory :> bytes (res,512)])`,
  REJ_UNIFORM_GROUP_SETUP_TAC THEN
  REJ_UNIFORM_CAND_TAC `L0:int16 list` `L1:int16 list` `c0:int16`
    `248` (1--9) "s9" THEN
  REJ_UNIFORM_CAND_TAC `L1:int16 list` `L2:int16 list` `c1:int16`
    `249` (10--15) "s15" THEN
  REJ_UNIFORM_CAND_TAC `L2:int16 list` `L3:int16 list` `c2:int16`
    `250` (16--23) "s23" THEN
  REJ_UNIFORM_CAND_TAC `L3:int16 list` `L4:int16 list` `c3:int16`
    `251` (24--29) "s29" THEN
  REJ_UNIFORM_CAND_TAC `L4:int16 list` `L5:int16 list` `c4:int16`
    `252` (30--35) "s35" THEN
  REJ_UNIFORM_CAND_TAC `L5:int16 list` `L6:int16 list` `c5:int16`
    `253` (36--43) "s43" THEN
  REJ_UNIFORM_CAND_TAC `L6:int16 list` `L7:int16 list` `c6:int16`
    `254` (44--49) "s49" THEN
  REJ_UNIFORM_CAND_TAC `L7:int16 list` `L8:int16 list` `c7:int16`
    `255` (50--54) "s54" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "cur" THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; DISCHARGE_MEMSAFE_ASM_TAC]);;

(* The loop tests compare pointers for equality only. *)

let WORD_ADD_LCANCEL_NUM = prove
 (`!(x:int32) a b.
     a < 2 EXP 32 /\ b < 2 EXP 32
     ==> (word_add x (word a) = word_add x (word b) <=> a = b)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM WORD_SUB_EQ_0] THEN
  REWRITE_TAC[WORD_RULE
    `word_sub (word_add x y) (word_add x z):int32 = word_sub y z`] THEN
  REWRITE_TAC[WORD_SUB_EQ_0] THEN MATCH_MP_TAC WORD_EQ_IMP THEN
  ASM_REWRITE_TAC[DIMINDEX_32]);;

let REJ_UNIFORM_LENGTH_LE = prove
 (`!(inlist:(12 word)list) k. LENGTH(REJ_SAMPLE(SUB_LIST(0,k) inlist)) <= k`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`inlist:(12 word)list`; `0`; `k:num`] REJ_UNIFORM_LENGTH_STEP)
    THEN
  REWRITE_TAC[ADD_CLAUSES; SUB_LIST_CLAUSES; REJ_SAMPLE_EMPTY; LENGTH]);;

(* The main loop ends when the input pointer reaches buf + MIN buflen 372. *)

let MLKEM_REJ_UNIFORM_TEST = prove
 (`!res buf buflen (inlist:(12 word)list) e g pc.
     buflen < 2 EXP 32 /\ 12 * g <= buflen /\
     nonoverlapping (res,512) (word pc,LENGTH mlkem_rej_uniform_mc)
     ==> ensures riscv
       (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
            read PC s = word (pc + 0x108) /\
            rej_uniform_prefix res buf buflen inlist e g s)
       (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
            read PC s = word (pc +
              (if 12 * g = MIN buflen 372 then 0x10c else 0x30)) /\
            rej_uniform_prefix res buf buflen inlist e g s)
       (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6; A7;
                   T0; T1; T2; T3; T4; T5; T6] ,,
            MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes (res,512)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rej_uniform_prefix;
    LENGTH_MLKEM_REJ_UNIFORM_MC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`buf:int32`; `12 * g`; `MIN buflen 372`]
               WORD_ADD_LCANCEL_NUM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  RISCV_STEPS_TAC MLKEM_REJ_UNIFORM_EXEC [1] THEN
  STATE_REWRITE_TAC `s1:riscvstate`
   [ASSUME `word_add buf (word (12 * g)) = word_add buf (word (MIN buflen 372))
            <=> 12 * g = MIN buflen 372`] THEN
  ASM_CASES_TAC `12 * g = MIN buflen 372` THENL
   [STATE_REWRITE_TAC `s1:riscvstate`
     [EQT_INTRO(ASSUME `12 * g = MIN buflen 372`)];
    STATE_REWRITE_TAC `s1:riscvstate`
     [EQF_INTRO(ASSUME `~(12 * g = MIN buflen 372)`)]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_MEMSAFE_ASM_TAC);;

(* The main loop runs MIN buflen 372 DIV 12 groups, at most 31. *)

let REJ_UNIFORM_MAIN_COUNT = prove
 (`!n. 12 * (MIN n 372 DIV 12) <= n /\ MIN n 372 DIV 12 <= 31 /\
       (12 divides n /\ 0 < n
        ==> 0 < MIN n 372 DIV 12 /\ 12 * (MIN n 372 DIV 12) = MIN n 372)`,
  GEN_TAC THEN REPEAT CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `MIN n 372` THEN REWRITE_TAC[DIV_MUL_LE] THEN
    REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    TRANS_TAC LE_TRANS `372 DIV 12` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIV_MONO THEN REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN
      ASM_ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV];
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o REWRITE_RULE[divides])
      THEN
    SUBGOAL_THEN `MIN (12 * d) 372 = 12 * MIN d 31` SUBST1_TAC THENL
     [REWRITE_TAC[MIN] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      SIMP_TAC[DIV_MULT; ARITH_EQ] THEN REWRITE_TAC[MIN] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC]]);;

let MLKEM_REJ_UNIFORM_LOOP = prove
 (`!res buf buflen (inlist:(12 word)list) e pc.
    aligned 2 res /\ aligned 4 buf /\
    buflen < 2 EXP 32 /\ 8 * buflen = 12 * LENGTH inlist /\
    12 divides buflen /\ 0 < buflen /\
    nonoverlapping (res,512) (word pc,LENGTH mlkem_rej_uniform_mc) /\
    nonoverlapping (res,512) (buf,buflen)
    ==> ensures riscv
       (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
            read PC s = word (pc + 0x30) /\
            rej_uniform_prefix res buf buflen inlist e 0 s)
       (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
            read PC s = word (pc + 0x10c) /\
            rej_uniform_prefix res buf buflen inlist e
              (MIN buflen 372 DIV 12) s)
       (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6; A7;
                   T0; T1; T2; T3; T4; T5; T6] ,,
            MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes (res,512)])`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC `buflen:num` REJ_UNIFORM_MAIN_COUNT) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `N = MIN buflen 372 DIV 12` THEN
  ABBREV_TAC `M = MIN buflen 372` THEN STRIP_TAC THEN
  ENSURES_WHILE_UP_TAC `N:num` `pc + 0x30` `pc + 0x108`
   `\i s. rej_uniform_prefix res buf buflen inlist e i s` THEN
  REPEAT CONJ_TAC THENL
  [ASM_ARITH_TAC;
   ENSURES_INIT_TAC "s0" THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
   X_GEN_TAC `i:num` THEN STRIP_TAC THEN
   MATCH_MP_TAC MLKEM_REJ_UNIFORM_MAIN_GROUP THEN ASM_REWRITE_TAC[] THEN
   MP_TAC(SPECL [`inlist:(12 word)list`; `8 * i`] REJ_UNIFORM_LENGTH_LE) THEN
   ASM_ARITH_TAC;
   X_GEN_TAC `i:num` THEN STRIP_TAC THEN
   MP_TAC(SPECL [`res:int32`; `buf:int32`; `buflen:num`;
                 `inlist:(12 word)list`; `e:((32)address_uarch_event)list`;
                 `i:num`; `pc:num`] MLKEM_REJ_UNIFORM_TEST) THEN
   ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `~(12 * i = M)` (fun th -> REWRITE_TAC[th]) THEN
   ASM_ARITH_TAC;
   MP_TAC(SPECL [`res:int32`; `buf:int32`; `buflen:num`;
                 `inlist:(12 word)list`; `e:((32)address_uarch_event)list`;
                 `N:num`; `pc:num`] MLKEM_REJ_UNIFORM_TEST) THEN
   ASM_REWRITE_TAC[]]);;

(* The tail loop and the return block. *)

let REJ_UNIFORM_PREFIX_STEP = prove
 (`!(inlist:(12 word)list) n.
     n < LENGTH inlist
     ==> REJ_SAMPLE (SUB_LIST(0,n + 1) inlist) =
         rej_uniform_step (REJ_SAMPLE (SUB_LIST(0,n) inlist))
           (word_zx(EL n inlist))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES; REJ_SAMPLE_APPEND; rej_uniform_step]
    THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `SUB_LIST(n,1) (inlist:(12 word)list) = [EL n inlist]`
    SUBST1_TAC THENL
   [ASM_SIMP_TAC[SUB_LIST_1]; ALL_TAC] THEN
  REWRITE_TAC[REJ_SAMPLE; MAP; FILTER] THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let REJ_UNIFORM_EL_GROUP = prove
 (`!(inlist:(12 word)list) g j.
     8 * g + 8 <= LENGTH inlist /\ j < 8
     ==> EL j (MAP (word_zx:12 word->int16) (SUB_LIST(8 * g,8) inlist)) =
         word_zx(EL (8 * g + j) inlist)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `j < LENGTH(SUB_LIST(8 * g,8) (inlist:(12 word)list))`
    ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EL_MAP; EL_SUB_LIST] THEN REWRITE_TAC[ADD_SYM]);;

let rej_uniform_done = new_definition
 `rej_uniform_done res buf buflen (inlist:(12 word)list) e k s <=>
    let outlist = REJ_SAMPLE (SUB_LIST (0,k) inlist) in
    let outlen = LENGTH outlist in
    read A0 s = res /\
    read A3 s = word_add res (word (2 * outlen)) /\
    read (memory :> bytes (res,2 * outlen)) s = num_of_wordlist outlist /\
    (?e2. read events s = APPEND e2 e /\
          memaccess_inbounds e2 [buf,buflen; res,512] [res,512])`;;

let REJ_UNIFORM_PREFIX_DONE = prove
 (`!res buf buflen (inlist:(12 word)list) e g s.
     rej_uniform_prefix res buf buflen inlist e g s
     ==> rej_uniform_done res buf buflen inlist e (8 * g) s`,
  REWRITE_TAC[rej_uniform_prefix; rej_uniform_done] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN SIMP_TAC[]);;

let EXIT_TAC k =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
  EXISTS_TAC k THEN REWRITE_TAC[rej_uniform_done] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  TRY(CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  EXPAND_TAC "cur" THEN DISCHARGE_MEMSAFE_ASM_TAC;;

let REJ_UNIFORM_FULL = prove
 (`!(res:int32) n.
     n <= 256
     ==> (word_add res (word (2 * n)) = word_add res (word 512) <=> n = 256)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`res:int32`; `2 * n`; `512`] WORD_ADD_LCANCEL_NUM) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN ARITH_TAC]);;

(* The test after a store in the tail loop: leave if the output is full. *)

let BRANCH_TAC l k step s =
  let sv = mk_var(s,`:riscvstate`) in
  let n = mk_comb(`LENGTH:int16 list->num`, l) in
  let full = mk_eq(n, `256`) in
  MP_TAC(SPECL [`res:int32`; n] REJ_UNIFORM_FULL) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    RISCV_STEPS_TAC MLKEM_REJ_UNIFORM_EXEC [step] THEN
    STATE_REWRITE_TAC sv [th]) THEN
  ASM_CASES_TAC full THENL
   [STATE_REWRITE_TAC sv [ASSUME full] THEN
    RULE_ASSUM_TAC(fun th -> if vfree_in sv (concl th)
                             then CONV_RULE NUM_REDUCE_CONV th else th) THEN
    EXIT_TAC k;
    SUBGOAL_THEN (mk_binop `(<=):num->num->bool` n `255`) ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STATE_REWRITE_TAC sv [EQF_INTRO(ASSUME (mk_neg full))]];;

(* REJ_SAMPLE of the first 8 * g + k candidates is the prefix Lk. *)

let PARTIAL_PREFIX_TAC k =
  let ks = string_of_int k and kp = string_of_int (k - 1) in
  let prev = if k = 1 then "8 * g" else "8 * g + " ^ kp in
  SUBGOAL_THEN
   (parse_term("REJ_SAMPLE (SUB_LIST(0,8 * g + " ^ ks ^
               ") (inlist:(12 word)list)) = L" ^ ks))
   ASSUME_TAC THENL
   [(if k = 1 then ALL_TAC else
     REWRITE_TAC[ARITH_RULE(parse_term
       ("8 * g + " ^ ks ^ " = (" ^ prev ^ ") + 1"))]) THEN
    MP_TAC(SPECL [`inlist:(12 word)list`; parse_term prev]
                 REJ_UNIFORM_PREFIX_STEP) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `8 * g + 8 <= LENGTH(inlist:(12 word)list)` THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`inlist:(12 word)list`; `g:num`; parse_term kp]
                 REJ_UNIFORM_EL_GROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* One pass of the tail loop, with its eight early exits. *)

let MLKEM_REJ_UNIFORM_TAIL_GROUP = prove
 (`!res buf buflen (inlist:(12 word)list) pc e g.
     aligned 2 res /\ aligned 4 buf /\
     buflen < 2 EXP 32 /\ 8 * buflen = 12 * LENGTH inlist /\ 12 divides buflen
       /\
     12 * g + 12 <= buflen /\
     LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * g) inlist)) <= 255 /\
     nonoverlapping (res,512) (word pc,LENGTH mlkem_rej_uniform_mc) /\
     nonoverlapping (res,512) (buf,buflen)
     ==> ensures riscv
           (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
                read PC s = word (pc + 0x110) /\
                rej_uniform_prefix res buf buflen inlist e g s)
           (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
                ((read PC s = word (pc + 0x20c) /\
                  ?k. k <= LENGTH inlist /\
                      LENGTH (REJ_SAMPLE (SUB_LIST (0,k) inlist)) <= 256 /\
                      (k = LENGTH inlist \/
                       LENGTH (REJ_SAMPLE (SUB_LIST (0,k) inlist)) = 256) /\
                      rej_uniform_done res buf buflen inlist e k s) \/
                 (read PC s = word (pc + 0x110) /\
                  12 * (g + 1) + 12 <= buflen /\
                  LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * (g + 1)) inlist)) <= 255
                    /\
                  rej_uniform_prefix res buf buflen inlist e (g + 1) s)))
           (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6; A7;
                       T0; T1; T2; T3; T4; T5; T6] ,,
            MAYCHANGE [events] ,,
            MAYCHANGE [memory :> bytes (res,512)])`,
  REJ_UNIFORM_GROUP_SETUP_TAC THEN
  MAP_EVERY PARTIAL_PREFIX_TAC [1; 2; 3; 4; 5; 6; 7] THEN
  REJ_UNIFORM_CAND_TAC `L0:int16 list` `L1:int16 list` `c0:int16`
    `255` (1--9) "s9" THEN
  BRANCH_TAC `L1:int16 list` `8 * g + 1` 10 "s10" THEN
  REJ_UNIFORM_CAND_TAC `L1:int16 list` `L2:int16 list` `c1:int16`
    `255` (11--16) "s16" THEN
  BRANCH_TAC `L2:int16 list` `8 * g + 2` 17 "s17" THEN
  REJ_UNIFORM_CAND_TAC `L2:int16 list` `L3:int16 list` `c2:int16`
    `255` (18--25) "s25" THEN
  BRANCH_TAC `L3:int16 list` `8 * g + 3` 26 "s26" THEN
  REJ_UNIFORM_CAND_TAC `L3:int16 list` `L4:int16 list` `c3:int16`
    `255` (27--32) "s32" THEN
  BRANCH_TAC `L4:int16 list` `8 * g + 4` 33 "s33" THEN
  REJ_UNIFORM_CAND_TAC `L4:int16 list` `L5:int16 list` `c4:int16`
    `255` (34--39) "s39" THEN
  BRANCH_TAC `L5:int16 list` `8 * g + 5` 40 "s40" THEN
  REJ_UNIFORM_CAND_TAC `L5:int16 list` `L6:int16 list` `c5:int16`
    `255` (41--48) "s48" THEN
  BRANCH_TAC `L6:int16 list` `8 * g + 6` 49 "s49" THEN
  REJ_UNIFORM_CAND_TAC `L6:int16 list` `L7:int16 list` `c6:int16`
    `255` (50--55) "s55" THEN
  BRANCH_TAC `L7:int16 list` `8 * g + 7` 56 "s56" THEN
  REJ_UNIFORM_CAND_TAC `L7:int16 list` `L8:int16 list` `c7:int16`
    `255` (57--61) "s61" THEN
  BRANCH_TAC `L8:int16 list` `8 * g + 8` 62 "s62" THEN
  SUBGOAL_THEN `word_add cur (word 12):int32 = word_add buf (word (12 * g + 12))`
    ASSUME_TAC THENL [EXPAND_TAC "cur" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  MP_TAC(SPECL [`buf:int32`; `12 * g + 12`; `buflen:num`]
               WORD_ADD_LCANCEL_NUM) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    RISCV_STEPS_TAC MLKEM_REJ_UNIFORM_EXEC [63] THEN
    STATE_REWRITE_TAC `s63:riscvstate`
      [ASSUME `word_add cur (word 12):int32 =
               word_add buf (word (12 * g + 12))`] THEN
    STATE_REWRITE_TAC `s63:riscvstate` [th]) THEN
  ASM_CASES_TAC `12 * g + 12 = buflen` THENL
   [ALL_TAC;
    STATE_REWRITE_TAC `s63:riscvstate`
      [EQF_INTRO(ASSUME `~(12 * g + 12 = buflen)`)] THEN
    SUBGOAL_THEN `12 * g + 24 <= buflen` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_divides o concl)) THEN
      DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o REWRITE_RULE[divides])
        THEN
      MAP_EVERY UNDISCH_TAC [`12 * g + 12 <= 12 * d`;
                             `~(12 * g + 12 = 12 * d)`] THEN
      REWRITE_TAC[ARITH_RULE `12 * g + 12 = 12 * (g + 1) /\
                              12 * g + 24 = 12 * (g + 2)`;
                  LE_MULT_LCANCEL; EQ_MULT_LCANCEL] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `(12 * g + 12) + 12 = 12 * g + 24`] THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "cur" THEN DISCHARGE_MEMSAFE_ASM_TAC] THEN
  STATE_REWRITE_TAC `s63:riscvstate`
    [EQT_INTRO(ASSUME `12 * g + 12 = buflen`)] THEN
  SUBGOAL_THEN `8 * g + 8 = LENGTH(inlist:(12 word)list)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`8 * buflen = 12 * LENGTH(inlist:(12 word)list)`;
                           `12 * g + 12 = buflen`] THEN ARITH_TAC;
    ALL_TAC] THEN
  (ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
    EXISTS_TAC `8 * g + 8` THEN REWRITE_TAC[rej_uniform_done] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[LE_REFL] THEN
    TRY(CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    EXPAND_TAC "cur" THEN DISCHARGE_MEMSAFE_ASM_TAC));;

(* The tail loop runs until the output is full or the input is used up. *)

let ENSURES_SPLIT = prove
 (`!(step:A->A->bool) P1 P2 Q C.
     ensures step P1 Q C /\ ensures step P2 Q C
     ==> ensures step (\s. P1 s \/ P2 s) Q C`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let rej_uniform_finished = new_definition
 `rej_uniform_finished res buf buflen (inlist:(12 word)list) e s <=>
    ?k. k <= LENGTH inlist /\
        LENGTH (REJ_SAMPLE (SUB_LIST (0,k) inlist)) <= 256 /\
        (k = LENGTH inlist \/
         LENGTH (REJ_SAMPLE (SUB_LIST (0,k) inlist)) = 256) /\
        rej_uniform_done res buf buflen inlist e k s`;;

let MLKEM_REJ_UNIFORM_TAIL = prove
 (`!res buf buflen (inlist:(12 word)list) pc e g.
     aligned 2 res /\ aligned 4 buf /\
     buflen < 2 EXP 32 /\ 8 * buflen = 12 * LENGTH inlist /\ 12 divides buflen
       /\
     nonoverlapping (res,512) (word pc,LENGTH mlkem_rej_uniform_mc) /\
     nonoverlapping (res,512) (buf,buflen) /\
     12 * g + 12 <= buflen /\
     LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * g) inlist)) <= 255
     ==> ensures riscv
           (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
                read PC s = word (pc + 0x110) /\
                rej_uniform_prefix res buf buflen inlist e g s)
           (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
                read PC s = word (pc + 0x20c) /\
                rej_uniform_finished res buf buflen inlist e s)
           (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6; A7;
                       T0; T1; T2; T3; T4; T5; T6] ,,
            MAYCHANGE [events] ,,
            MAYCHANGE [memory :> bytes (res,512)])`,
  REPEAT GEN_TAC THEN WF_INDUCT_TAC `buflen - 12 * g` THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
  EXISTS_TAC
   `\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
        ((read PC s = word (pc + 0x20c) /\
          rej_uniform_finished res buf buflen inlist e s) \/
         (read PC s = word (pc + 0x110) /\
          12 * (g + 1) + 12 <= buflen /\
          LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * (g + 1)) inlist)) <= 255 /\
          rej_uniform_prefix res buf buflen inlist e (g + 1) s))` THEN
  REPEAT CONJ_TAC THENL
   [MAYCHANGE_IDEMPOT_TAC;
    REWRITE_TAC[rej_uniform_finished] THEN
    MATCH_MP_TAC MLKEM_REJ_UNIFORM_TAIL_GROUP THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_OR_DISTRIB] THEN MATCH_MP_TAC ENSURES_SPLIT THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ENSURES_ALREADY THEN CONJ_TAC THENL
       [SIMP_TAC[];
                SUBSUMED_ID_MAYCHANGE_TAC];
      CONV_TAC(RATOR_CONV(RATOR_CONV(RAND_CONV(ABS_CONV(REWRITE_CONV
        [TAUT `a /\ b /\ c /\ d /\ e <=> c /\ d /\ a /\ b /\ e`]))))) THEN
      REWRITE_TAC[ENSURES_CONSTANT_PRECONDITION_CONJUNCTS] THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`buflen:num`; `g + 1`]) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]]]);;

let REJ_UNIFORM_FINAL_PREFIX = prove
 (`!(inlist:(12 word)list) n.
     LENGTH(REJ_SAMPLE(SUB_LIST(0,n) inlist)) <= 256 /\
     (n = LENGTH inlist \/ LENGTH(REJ_SAMPLE(SUB_LIST(0,n) inlist)) = 256)
     ==> SUB_LIST(0,256) (REJ_SAMPLE inlist) =
         REJ_SAMPLE(SUB_LIST(0,n) inlist)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(SIMP_RULE[SUB_LIST_REFL; LE_REFL]) THEN
    ASM_SIMP_TAC[SUB_LIST_REFL; LE_REFL];
    MP_TAC(ISPECL [`inlist:(12 word)list`; `n:num`] SUB_LIST_TOPSPLIT) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
      [SYM th]) THEN REWRITE_TAC[REJ_SAMPLE_APPEND] THEN
    ASM_SIMP_TAC[SUB_LIST_APPEND_LEFT; SUB_LIST_REFL; LE_REFL]]);;

let REJ_UNIFORM_COUNT_WORD = prove
 (`!(res:int32) n. n <= 256
     ==> word_ushr (word_sub (word_add res (word (2 * n))) res) 1 = word n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add res x) res:int32 = x`] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_USHR; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `2 * n < 2 EXP 32 /\ n < 2 EXP 32` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_LT]] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ]);;

(* The return block computes the number of coefficients written. *)

let MLKEM_REJ_UNIFORM_RETURN = prove
 (`!res buf buflen (inlist:(12 word)list) pc e.
     nonoverlapping (res,512) (word pc,LENGTH mlkem_rej_uniform_mc)
     ==> ensures riscv
           (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
                read PC s = word (pc + 0x20c) /\
                rej_uniform_finished res buf buflen inlist e s)
           (\s. read PC s = word (pc + 0x214) /\
                let outlist = SUB_LIST(0,256) (REJ_SAMPLE inlist) in
                C_RETURN s = word(LENGTH outlist) /\
                read (memory :> bytes(res,2 * LENGTH outlist)) s =
                  num_of_wordlist outlist /\
                ?e2. read events s = APPEND e2 e /\
                     memaccess_inbounds e2 [buf,buflen; res,512] [res,512])
           (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6; A7;
                       T0; T1; T2; T3; T4; T5; T6] ,,
            MAYCHANGE [events] ,,
            MAYCHANGE [memory :> bytes (res,512)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rej_uniform_finished; rej_uniform_done;
    LENGTH_MLKEM_REJ_UNIFORM_MC] THEN
  DISCH_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))
    THEN
  FIRST_X_ASSUM(CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(SPECL [`inlist:(12 word)list`; `k:num`] REJ_UNIFORM_FINAL_PREFIX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  ABBREV_TAC `outlen = LENGTH(REJ_SAMPLE(SUB_LIST(0,k) (inlist:(12
    word)list)))` THEN
  RISCV_STEPS_TAC MLKEM_REJ_UNIFORM_EXEC (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[C_RETURN] THEN
  ASM_SIMP_TAC[REJ_UNIFORM_COUNT_WORD] THEN
  EXISTS_TAC `e2:((32)address_uarch_event)list` THEN ASM_REWRITE_TAC[]);;

(* The check at 0x10c leads either straight to the return or into the
   tail loop. *)

let MLKEM_REJ_UNIFORM_TAIL_ENTRY = prove
 (`!res buf buflen (inlist:(12 word)list) pc e N.
     aligned 2 res /\ aligned 4 buf /\
     buflen < 2 EXP 32 /\ 8 * buflen = 12 * LENGTH inlist /\ 12 divides buflen
       /\
     nonoverlapping (res,512) (word pc,LENGTH mlkem_rej_uniform_mc) /\
     nonoverlapping (res,512) (buf,buflen) /\
     12 * N <= buflen /\ N <= 31
     ==> ensures riscv
           (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
                read PC s = word (pc + 0x10c) /\
                rej_uniform_prefix res buf buflen inlist e N s)
           (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
                read PC s = word (pc + 0x20c) /\
                rej_uniform_finished res buf buflen inlist e s)
           (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6; A7;
                       T0; T1; T2; T3; T4; T5; T6] ,,
            MAYCHANGE [events] ,,
            MAYCHANGE [memory :> bytes (res,512)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`inlist:(12 word)list`; `8 * N`] REJ_UNIFORM_LENGTH_LE) THEN
  DISCH_TAC THEN
  ABBREV_TAC `len = LENGTH (REJ_SAMPLE (SUB_LIST (0,8 * N) (inlist:(12
    word)list)))` THEN
  MP_TAC(SPECL [`buf:int32`; `12 * N`; `buflen:num`] WORD_ADD_LCANCEL_NUM) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ASM_CASES_TAC `12 * N = buflen` THENL
   [SUBGOAL_THEN `LENGTH(inlist:(12 word)list) = 8 * N` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[rej_uniform_prefix; rej_uniform_finished; rej_uniform_done;
      LENGTH_MLKEM_REJ_UNIFORM_MC] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    RISCV_STEPS_TAC MLKEM_REJ_UNIFORM_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `8 * N` THEN ASM_REWRITE_TAC[LE_REFL] THEN
    TRY(CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN DISCHARGE_MEMSAFE_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `12 * N + 12 <= buflen` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_divides o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
    MAP_EVERY UNDISCH_TAC [`12 * N <= 12 * d`; `~(12 * N = 12 * d)`] THEN
    REWRITE_TAC[ARITH_RULE `12 * N + 12 = 12 * (N + 1)`;
                LE_MULT_LCANCEL; EQ_MULT_LCANCEL] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x110`
   `\s. rej_uniform_prefix res buf buflen inlist e N s` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rej_uniform_prefix; LENGTH_MLKEM_REJ_UNIFORM_MC] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    RISCV_STEPS_TAC MLKEM_REJ_UNIFORM_EXEC [1] THEN
    STATE_REWRITE_TAC `s1:riscvstate`
      [ASSUME `word_add buf (word (12 * N)):int32 =
               word_add buf (word buflen) <=> 12 * N = buflen`;
       ASSUME `~(12 * N = buflen)`] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_MEMSAFE_ASM_TAC;
    MATCH_MP_TAC MLKEM_REJ_UNIFORM_TAIL THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC]);;

(* Functional correctness and memory safety of the core, up to the return. *)

let MLKEM_REJ_UNIFORM_CORRECT_MEMSAFE = prove
 (`!res buf buflen (inlist:(12 word)list) pc e.
     aligned 2 res /\ aligned 4 buf /\
     12 divides val buflen /\ 0 < val buflen /\
     8 * val buflen = 12 * LENGTH inlist /\
     nonoverlapping (res,512) (word pc,LENGTH mlkem_rej_uniform_mc) /\
     nonoverlapping (res,512) (buf,val buflen)
     ==> ensures riscv
          (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
               read PC s = word pc /\ C_ARGUMENTS [res;buf;buflen] s /\
               read (memory :> bytes(buf,val buflen)) s = num_of_wordlist
                 inlist /\
               read events s = e)
          (\s. read PC s = word (pc + 0x214) /\
               let outlist = SUB_LIST(0,256) (REJ_SAMPLE inlist) in
               C_RETURN s = word(LENGTH outlist) /\
               read (memory :> bytes(res,2 * LENGTH outlist)) s =
                 num_of_wordlist outlist /\
               ?e2. read events s = APPEND e2 e /\
                    memaccess_inbounds e2 [buf,val buflen; res,512] [res,512])
          (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6; A7;
                      T0; T1; T2; T3; T4; T5; T6] ,,
            MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(res,512)])`,
  MAP_EVERY X_GEN_TAC [`res:int32`; `buf:int32`; `buflen:int32`] THEN
  MAP_EVERY X_GEN_TAC [`inlist:(12 word)list`; `pc:num`;
    `e:((32)address_uarch_event)list`] THEN
  ABBREV_TAC `n = val(buflen:int32)` THEN
  SUBGOAL_THEN `buflen:int32 = word n /\ n < 2 EXP 32` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[WORD_VAL] THEN
    MP_TAC(ISPEC `buflen:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` REJ_UNIFORM_MAIN_COUNT) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `N = MIN n 372 DIV 12` THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 0x20c`
   `\s. rej_uniform_finished res buf n inlist e s` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MLKEM_REJ_UNIFORM_RETURN THEN
    ASM_REWRITE_TAC[]] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x30`
   `\s. rej_uniform_prefix res buf n inlist e 0 s` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MLKEM_REJ_UNIFORM_INIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x10c`
   `\s. rej_uniform_prefix res buf n inlist e N s` THEN
  CONJ_TAC THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC MLKEM_REJ_UNIFORM_LOOP THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MLKEM_REJ_UNIFORM_TAIL_ENTRY THEN ASM_REWRITE_TAC[]]);;

(* The theorems for a call of the routine. *)

let REJ_UNIFORM_PROJECT_TAC starting_events =
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:riscvstate` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`res:int32`; `buf:int32`; `buflen:int32`;
    `inlist:(12 word)list`; `pc:num`; starting_events]
    MLKEM_REJ_UNIFORM_CORRECT_MEMSAFE) THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV let_CONV)) THEN
  ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:riscvstate`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  SIMP_TAC[];;

let MLKEM_REJ_UNIFORM_CORRECT = prove
 (`!res buf buflen (inlist:(12 word)list) pc.
     aligned 2 res /\ aligned 4 buf /\
     12 divides val buflen /\ 0 < val buflen /\
     8 * val buflen = 12 * LENGTH inlist /\
     nonoverlapping (res,512) (word pc,LENGTH mlkem_rej_uniform_mc) /\
     nonoverlapping (res,512) (buf,val buflen)
     ==> ensures riscv
          (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
               read PC s = word pc /\ C_ARGUMENTS [res;buf;buflen] s /\
               read (memory :> bytes(buf,val buflen)) s = num_of_wordlist
                 inlist)
          (\s. read PC s = word (pc + 0x214) /\
               let outlist = SUB_LIST(0,256) (REJ_SAMPLE inlist) in
               let outlen = LENGTH outlist in
               C_RETURN s = word outlen /\
               read (memory :> bytes(res,2 * outlen)) s = num_of_wordlist
                 outlist)
          (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6; A7;
                      T0; T1; T2; T3; T4; T5; T6] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(res,512)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REJ_UNIFORM_PROJECT_TAC `read events s0`);;

(* NOTE: This must be kept in sync with the CBMC specification
 * in mlkem/src/native/rv32im/src/arith_native_rv32im.h *)

let MLKEM_REJ_UNIFORM_SUBROUTINE_CORRECT = prove
 (`!res buf buflen (inlist:(12 word)list) pc returnaddress.
     aligned 2 res /\ aligned 4 buf /\ aligned 4 returnaddress /\
     12 divides val buflen /\ 0 < val buflen /\
     8 * val buflen = 12 * LENGTH inlist /\
     nonoverlapping (res,512) (word pc,LENGTH mlkem_rej_uniform_mc) /\
     nonoverlapping (res,512) (buf,val buflen)
     ==> ensures riscv
          (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
               read PC s = word pc /\ read RA s = returnaddress /\
               C_ARGUMENTS [res;buf;buflen] s /\
               read (memory :> bytes(buf,val buflen)) s = num_of_wordlist
                 inlist)
          (\s. read PC s = returnaddress /\
               let outlist = SUB_LIST(0,256) (REJ_SAMPLE inlist) in
               let outlen = LENGTH outlist in
               C_RETURN s = word outlen /\
               read (memory :> bytes(res,2 * outlen)) s = num_of_wordlist
                 outlist)
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(res,512)])`,
  let conv = TOP_DEPTH_CONV let_CONV THENC
    REWRITE_CONV[fst MLKEM_REJ_UNIFORM_EXEC] in
  CONV_TAC conv THEN RISCV_ADD_RETURN_NOSTACK_TAC MLKEM_REJ_UNIFORM_EXEC
    (CONV_RULE conv MLKEM_REJ_UNIFORM_CORRECT));;

let MLKEM_REJ_UNIFORM_MEMSAFE = prove
 (`!res buf buflen (inlist:(12 word)list) pc e.
     aligned 2 res /\ aligned 4 buf /\
     12 divides val buflen /\ 0 < val buflen /\
     8 * val buflen = 12 * LENGTH inlist /\
     nonoverlapping (res,512) (word pc,LENGTH mlkem_rej_uniform_mc) /\
     nonoverlapping (res,512) (buf,val buflen)
     ==> ensures riscv
          (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
               read PC s = word pc /\ C_ARGUMENTS [res;buf;buflen] s /\
               read (memory :> bytes(buf,val buflen)) s = num_of_wordlist
                 inlist /\
               read events s = e)
          (\s. read PC s = word (pc + 0x214) /\
               ?e2. read events s = APPEND e2 e /\
                    memaccess_inbounds e2 [buf,val buflen; res,512] [res,512])
          (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6; A7;
                      T0; T1; T2; T3; T4; T5; T6] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(res,512)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REJ_UNIFORM_PROJECT_TAC `e:((32)address_uarch_event)list`);;

let MLKEM_REJ_UNIFORM_SUBROUTINE_MEMSAFE = prove
 (`!res buf buflen (inlist:(12 word)list) pc e returnaddress.
     aligned 2 res /\ aligned 4 buf /\ aligned 4 returnaddress /\
     12 divides val buflen /\ 0 < val buflen /\
     8 * val buflen = 12 * LENGTH inlist /\
     nonoverlapping (res,512) (word pc,LENGTH mlkem_rej_uniform_mc) /\
     nonoverlapping (res,512) (buf,val buflen)
     ==> ensures riscv
          (\s. aligned_bytes_loaded s (word pc) mlkem_rej_uniform_mc /\
               read PC s = word pc /\ read RA s = returnaddress /\
               C_ARGUMENTS [res;buf;buflen] s /\
               read (memory :> bytes(buf,val buflen)) s = num_of_wordlist
                 inlist /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               ?e2. read events s = APPEND e2 e /\
                    memaccess_inbounds e2 [buf,val buflen; res,512] [res,512])
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(res,512)])`,
  let conv = REWRITE_CONV[fst MLKEM_REJ_UNIFORM_EXEC] in
  CONV_TAC conv THEN RISCV_ADD_RETURN_NOSTACK_TAC MLKEM_REJ_UNIFORM_EXEC
    (CONV_RULE conv MLKEM_REJ_UNIFORM_MEMSAFE) THEN
  DISCHARGE_MEMSAFE_ASM_TAC);;
