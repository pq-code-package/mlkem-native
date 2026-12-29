(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Conversion of polynomial coefficients to Montgomery form.                 *)
(* ========================================================================= *)

(* This file proves that the RV32 routine multiplies each coefficient of `a` by the Montgomery factor 2^16 modulo q = 3329.
   `MLKEM_POLY_TOMONT_CORE_CORRECT` proves the result for the main loop.
   `MLKEM_POLY_TOMONT_SUBROUTINE_CORRECT` proves the same result for a normal call to the
   complete function: it starts at the function entry and returns to the
   caller.
   `MLKEM_POLY_TOMONT_SUBROUTINE_SAFE` proves that the function accesses only the
   permitted memory and that its instruction and memory-access trace does
   not depend on the coefficients.

   The trace theorem assumes that RV32 `MUL` and `MULH` have
   operand-independent latency. The model therefore emits no
   microarchitectural timing event for either instruction. *)

needs "s2n_bignum/riscv/proofs/base.ml";;

(**** print_literal_from_elf "riscv32/mlkem/mlkem_poly_tomont_rv32im_asm.o";;
 ****)

let mlkem_poly_tomont_mc = define_assert_from_elf
  "mlkem_poly_tomont_mc"
  "riscv32/mlkem/mlkem_poly_tomont_rv32im_asm.o"
(*** BYTECODE START ***)
[
  0x0d0102b7;       (* riscv_LUI T0 (word 218169344) *)
  0xafb776b7;       (* riscv_LUI A3 (word 2948034560) *)
  0x80c68693;       (* riscv_ADDI A3 A3 (word 4294965260) *)
  0x00050393;       (* riscv_ADDI T2 A0 (word 0) *)
  0x20050e13;       (* riscv_ADDI T3 A0 (word 512) *)
  0x00039603;       (* riscv_LH A2 T2 (word 0) *)
  0x02d60633;       (* riscv_MUL A2 A2 A3 *)
  0x41065613;       (* riscv_SRAI A2 A2 16 *)
  0x00860613;       (* riscv_ADDI A2 A2 (word 8) *)
  0x02561633;       (* riscv_MULH A2 A2 T0 *)
  0x00c39023;       (* riscv_SH A2 T2 (word 0) *)
  0x00238393;       (* riscv_ADDI T2 T2 (word 2) *)
  0xffc392e3;       (* riscv_BNE T2 T3 (word 4294967268) *)
  0x00008067       (* riscv_JALR ZERO RA (word 0) *)
];;
(*** BYTECODE END ***)

let MLKEM_POLY_TOMONT_EXEC = RISCV_MK_EXEC_RULE mlkem_poly_tomont_mc;;

needs "mlkem_native/riscv32/proofs/mlkem_specs_aux.ml";;

(* Proof outline:

   1. The checked bytecode above fixes the exact instructions being proved.
   2. `MLKEM_TOMONT_COEFF` proves that the instructions applied to one
      coefficient compute a representative of its product with 2^16, of
      absolute value at most 1664, by a Plantard multiplication.
   3. `MLKEM_POLY_TOMONT_CORE_EXACT` follows the 256-iteration loop and proves the exact
      word written to each coefficient.
   4. `MLKEM_POLY_TOMONT_CORE_CORRECT` and the subroutine theorems interpret that word and
      add the return to the caller. *)

let mlkem_rv32_tomont_coeff = define
 `mlkem_rv32_tomont_coeff (x:int16):int16 =
    word_zx (plantard (word 2948032524) (word_sx x))`;;

let MLKEM_TOMONT_COEFF = prove
 (`!x:int16.
     (ival(mlkem_rv32_tomont_coeff x) == &2 pow 16 * ival x) (mod &3329) /\
     abs(ival(mlkem_rv32_tomont_coeff x)) <= &1664`,
  GEN_TAC THEN REWRITE_TAC[mlkem_rv32_tomont_coeff] THEN
  MP_TAC(SPECL [`word_sx (x:int16):int32`; `word 2948032524:int32`;
                `&1036:int`; `&65536:int`] PLANTARD_CONST) THEN
  REWRITE_TAC[PLANTARD_INT16_INPUT] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[IVAL_WORD_SX_16_32] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IVAL_WORD_ZX_32_16_SMALL] THEN
  REWRITE_TAC[INT_ARITH `&65536 * x:int = x * &65536`] THEN
  ASM_REWRITE_TAC[]);;

let MLKEM_POLY_TOMONT_CORE_EXACT = prove
 (`!a:int32. !x:num->int16. !pc:num.
    aligned 2 a /\
    nonoverlapping ((word pc):int32,LENGTH mlkem_poly_tomont_mc) (a,512)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) mlkem_poly_tomont_mc /\
           read PC s = word pc /\
           C_ARGUMENTS [a] s /\
           (!i. i < 256 ==>
             read(memory :> bytes16(word_add a (word(2 * i)))) s = x i))
      (\s. read PC s = word (pc + 52) /\
           !i. i < 256 ==>
             read(memory :> bytes16(word_add a (word(2 * i)))) s =
             mlkem_rv32_tomont_coeff (x i))
      (MAYCHANGE [PC; T0; T2; T3; A2; A3] ,,
       MAYCHANGE [memory :> bytes(a,512)] ,,
       MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC [`a:int32`; `x:num->int16`; `pc:num`] THEN
  REWRITE_TAC[fst MLKEM_POLY_TOMONT_EXEC; C_ARGUMENTS] THEN
  REPEAT STRIP_TAC THEN
  ENSURES_WHILE_UP_TAC `256` `pc + 20` `pc + 48`
   `\i s.
      read T0 s = word 218169344 /\
      read A3 s = word 2948032524 /\
      read T3 s = word_add a (word 512) /\
      read T2 s = word_add a (word (2 * i)) /\
      (!j. j < 256
           ==> read (memory :> bytes16 (word_add a (word (2 * j)))) s =
               if j < i then mlkem_rv32_tomont_coeff (x j) else x j)` THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN
    RISCV_STEPS_TAC MLKEM_POLY_TOMONT_EXEC (1--5) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_ADD_0; MULT_CLAUSES; ARITH_RULE `~(j < 0)`] THEN
    CONV_TAC WORD_RULE;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 2 (word_add a (word (2 * i)):int32)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALIGNED_WORD_ADD_EQ; ALIGNED_WORD; DIMINDEX_32] THEN
      CONJ_TAC THENL
       [CONV_TAC NUM_DIVIDES_CONV;
        MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]];
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM
     (fun th ->
       let th' = check (fun th -> is_forall (concl th)) th in
       ASSUME_TAC (MP (SPEC `i:num` th') (ASSUME `i < 256`))) THEN
    RISCV_VSTEPS_TAC MLKEM_POLY_TOMONT_EXEC (1--5) THEN
    RISCV_STEP_TAC MLKEM_POLY_TOMONT_EXEC [] "s6" None
     (fun th -> LABEL_TAC "store_update" th THEN STRIP_TAC) THEN
    SUBGOAL_THEN
     `!j. j < 256
          ==> read (memory :> bytes16 (word_add a (word (2 * j)))) s6 =
              if j < i + 1 then mlkem_rv32_tomont_coeff (x j) else x j`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[ARITH_RULE `j < i + 1 <=> j < i \/ j = i`] THEN
      ASM_CASES_TAC `j:num = i` THEN ASM_REWRITE_TAC[] THENL
       [USE_THEN "store_update" (fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
        CONV_TAC(ONCE_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
        REWRITE_TAC[mlkem_rv32_tomont_coeff; plantard; riscv_mulh] THEN
        CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN ASM_REWRITE_TAC[];
        USE_THEN "store_update" (fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
        CONV_TAC(ONCE_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
        TRANS_TAC EQ_TRANS
         `read (memory :> bytes16 (word_add a (word (2 * j)))) s5` THEN
        CONJ_TAC THENL
         [READ_OVER_WRITE_TAC;
          FIRST_ASSUM
           (fun th ->
             let th' = check
              (fun th -> is_forall (concl th) &&
                         vfree_in `s5:riscvstate` (concl th)) th in
             ACCEPT_TAC (MP (SPEC `j:num` th') (ASSUME `j < 256`)))]];
      ALL_TAC] THEN
    DISCARD_OLDSTATE_TAC "s6" THEN
    RISCV_STEPS_TAC MLKEM_POLY_TOMONT_EXEC [7] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    RISCV_STEPS_TAC MLKEM_POLY_TOMONT_EXEC [1] THEN
    SUBGOAL_THEN `~(word_add a (word (2 * i)):int32 = word_add a (word 512))`
    ASSUME_TAC THENL
     [REWRITE_TAC[WORD_RULE
        `word_add a (word x):int32 = word_add a (word y) <=>
         (word x:int32) = word y`; WORD_EQ; DIMINDEX_32; CONG] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `2 * i < 4294967296` ASSUME_TAC THENL
       [UNDISCH_TAC `i:num < 256` THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[MOD_LT] THEN UNDISCH_TAC `i:num < 256` THEN ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ENSURES_INIT_TAC "s0" THEN
    RISCV_STEPS_TAC MLKEM_POLY_TOMONT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]]);;

let MLKEM_POLY_TOMONT_CORE_CORRECT = prove
 (`!a:int32. !x:num->int16. !pc:num.
    aligned 2 a /\
    nonoverlapping ((word pc):int32,LENGTH mlkem_poly_tomont_mc) (a,512)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) mlkem_poly_tomont_mc /\
           read PC s = word pc /\
           C_ARGUMENTS [a] s /\
           (!i. i < 256 ==>
             read(memory :> bytes16(word_add a (word(2 * i)))) s = x i))
      (\s. read PC s = word (pc + 52) /\
           !i. i < 256 ==>
             let zi = read(memory :> bytes16(word_add a (word(2 * i)))) s in
             (ival zi == tomont_3329 (ival o x) i) (mod &3329) /\
             abs(ival zi) <= &3328)
      (MAYCHANGE [PC; T0; T2; T3; A2; A3] ,,
       MAYCHANGE [memory :> bytes(a,512)] ,,
       MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int32`; `x:num->int16`; `pc:num`] MLKEM_POLY_TOMONT_CORE_EXACT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  SIMP_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[tomont_3329; o_THM] THEN
  MP_TAC(SPEC `(x:num->int16) i` MLKEM_TOMONT_COEFF) THEN
  REWRITE_TAC[INT_CONG_RREM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_INT_ARITH_TAC);;

(* NOTE: This must be kept in sync with the CBMC specification
 * in mlkem/src/native/rv32im/src/arith_native_rv32im.h *)

let MLKEM_POLY_TOMONT_SUBROUTINE_CORRECT = prove
 (`!a:int32. !x:num->int16. !pc:num. !returnaddress:int32.
    aligned 2 a /\
    aligned 4 returnaddress /\
    nonoverlapping ((word pc):int32,LENGTH mlkem_poly_tomont_mc) (a,512)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) mlkem_poly_tomont_mc /\
           read PC s = word pc /\
           read RA s = returnaddress /\
           C_ARGUMENTS [a] s /\
           (!i. i < 256 ==>
             read(memory :> bytes16(word_add a (word(2 * i)))) s = x i))
      (\s. read PC s = returnaddress /\
           !i. i < 256 ==>
             let zi = read(memory :> bytes16(word_add a (word(2 * i)))) s in
             (ival zi == tomont_3329 (ival o x) i) (mod &3329) /\
             abs(ival zi) <= &3328)
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(a,512)])`,
  REWRITE_TAC[fst MLKEM_POLY_TOMONT_EXEC] THEN
  RISCV_ADD_RETURN_NOSTACK_TAC MLKEM_POLY_TOMONT_EXEC
    (REWRITE_RULE[fst MLKEM_POLY_TOMONT_EXEC] MLKEM_POLY_TOMONT_CORE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory-safety proof.                                    *)
(*                                                                           *)
(* We assume that RV32 MUL and MULH have operand-independent latency. The    *)
(* model therefore emits no microarchitectural timing event for them.        *)
(* ------------------------------------------------------------------------- *)

needs "s2n_bignum/riscv/proofs/consttime.ml";;
needs "mlkem_native/riscv32/proofs/consttime_aux.ml";;

let mlkem_poly_tomont_rv32im_signature =
  ([("a","int16_t[static 256]","false")],
   "void",
   [("a","256",2)],
   [("a","256",2)],
   []);;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    mlkem_poly_tomont_rv32im_signature
    MLKEM_POLY_TOMONT_SUBROUTINE_CORRECT
    MLKEM_POLY_TOMONT_EXEC;;

let MLKEM_POLY_TOMONT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
     forall e a pc returnaddress.
       aligned 2 a /\
       aligned 4 returnaddress /\
       nonoverlapping (word pc,LENGTH mlkem_poly_tomont_mc) (a,512)
       ==> ensures riscv
           (\s. aligned_bytes_loaded s (word pc) mlkem_poly_tomont_mc /\
                read PC s = word pc /\
                read RA s = returnaddress /\
                C_ARGUMENTS [a] s /\
                read events s = e)
           (\s. read PC s = returnaddress /\
                exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events a pc returnaddress /\
                  memaccess_inbounds e2 [a,512] [a,512])
           (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars MLKEM_POLY_TOMONT_EXEC);;
