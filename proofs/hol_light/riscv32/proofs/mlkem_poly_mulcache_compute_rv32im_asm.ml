(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Multiplication cache for the base multiplication.                         *)
(* ========================================================================= *)

(* This file proves that the RV32 routine computes the
   multiplication cache of a polynomial in NTT domain: the odd coefficients
   of each degree-2 block multiplied by the block's twiddle and its negation.
   `MLKEM_POLY_MULCACHE_COMPUTE_CORE_CORRECT` proves the result for the main loop.
   `MLKEM_POLY_MULCACHE_COMPUTE_SUBROUTINE_CORRECT` proves the same result for a normal call to the
   complete function: it starts at the function entry and returns to the
   caller.
   `MLKEM_POLY_MULCACHE_COMPUTE_SUBROUTINE_SAFE` proves that the function accesses only the
   permitted memory and that its instruction and memory-access trace does
   not depend on the coefficients.

   The trace theorem assumes that RV32 `MUL` and `MULH` have
   operand-independent latency. The model therefore emits no
   microarchitectural timing event for either instruction. *)

needs "s2n_bignum/riscv/proofs/base.ml";;

(**** print_literal_from_elf "riscv32/mlkem/mlkem_poly_mulcache_compute_rv32im_asm.o";;
 ****)

let mlkem_poly_mulcache_compute_mc = define_assert_from_elf
  "mlkem_poly_mulcache_compute_mc"
  "riscv32/mlkem/mlkem_poly_mulcache_compute_rv32im_asm.o"
(*** BYTECODE START ***)
[
  0x0d0102b7;       (* riscv_LUI T0 (word 218169344) *)
  0x20058e13;       (* riscv_ADDI T3 A1 (word 512) *)
  0x00062783;       (* riscv_LW A5 A2 (word 0) *)
  0x00259683;       (* riscv_LH A3 A1 (word 2) *)
  0x00659703;       (* riscv_LH A4 A1 (word 6) *)
  0x02f686b3;       (* riscv_MUL A3 A3 A5 *)
  0x4106d693;       (* riscv_SRAI A3 A3 16 *)
  0x00868693;       (* riscv_ADDI A3 A3 (word 8) *)
  0x025696b3;       (* riscv_MULH A3 A3 T0 *)
  0x02f70733;       (* riscv_MUL A4 A4 A5 *)
  0x41075713;       (* riscv_SRAI A4 A4 16 *)
  0x00870713;       (* riscv_ADDI A4 A4 (word 8) *)
  0x02571733;       (* riscv_MULH A4 A4 T0 *)
  0x40e00733;       (* riscv_SUB A4 ZERO A4 *)
  0x00d51023;       (* riscv_SH A3 A0 (word 0) *)
  0x00e51123;       (* riscv_SH A4 A0 (word 2) *)
  0x00460613;       (* riscv_ADDI A2 A2 (word 4) *)
  0x00450513;       (* riscv_ADDI A0 A0 (word 4) *)
  0x00858593;       (* riscv_ADDI A1 A1 (word 8) *)
  0xfbc59ee3;       (* riscv_BNE A1 T3 (word 4294967228) *)
  0x00008067       (* riscv_JALR ZERO RA (word 0) *)
];;
(*** BYTECODE END ***)

let MLKEM_POLY_MULCACHE_COMPUTE_EXEC =
  RISCV_MK_EXEC_RULE mlkem_poly_mulcache_compute_mc;;

needs "mlkem_native/riscv32/proofs/mlkem_specs_aux.ml";;
needs "mlkem_native/riscv32/proofs/mlkem_rv32_zetas_table.ml";;

(* Proof outline:

   1. The checked bytecode above fixes the exact instructions being proved.
   2. `MULCACHE_EVEN_COEFF` and `MULCACHE_ODD_COEFF` prove, for each of the
      64 twiddle constants, that the Plantard multiplication by it (and the
      negated result) is congruent to the multiplication by the power of 17
      in the `mulcache` specification, with absolute value at most 1664.
   3. `MLKEM_POLY_MULCACHE_COMPUTE_CORE_EXACT` follows the 64-iteration loop and proves the exact
      words written to the cache.
   4. `MLKEM_POLY_MULCACHE_COMPUTE_CORE_CORRECT` and the subroutine theorems interpret those words
      and add the return to the caller. *)

(* For a concrete constant word c, discharge
   (ival(plantard c a) == ival a * k) (mod q) /\ abs(ival(plantard c a)) <= 1664
   with b and k computed numerically. *)
let PLANTARD_CONST_RULE (a:term) (c:term) =
  let cv =
    let th = WORD_RED_CONV (mk_comb(`ival:int32->int`, c)) in
    dest_intconst (rand(concl th)) in
  let q = Num.num_of_int 3329 and r32 = Num.power_num (Num.num_of_int 2) (Num.num_of_int 32) in
  let smod x m =
    let r = Num.mod_num x m in
    if Num.ge_num (Num.mult_num (Num.num_of_int 2) r) m then Num.sub_num r m else r in
  let b = smod (Num.mult_num cv q) r32 in
  let k = Num.mod_num (Num.mult_num (Num.minus_num b) (Num.num_of_int 1929)) q in
  let th = SPECL [a; c; mk_intconst b; mk_intconst k] PLANTARD_CONST in
  let ants = lhand(concl th) in
  let ath = prove(ants,
    REWRITE_TAC[PLANTARD_INT16_INPUT] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV) in
  MP th ath;;

let MULCACHE_CONG_STEP = prove
 (`!p x k k' n:int. (p == x * k) (mod n)
     ==> (k == k') (mod n) ==> (p == x * k') (mod n)`,
  INTEGER_TAC);;

let MULCACHE_CONG_STEP_NEG = prove
 (`!p x k k' n:int. (p == x * k) (mod n)
     ==> (--k == k') (mod n) ==> (--p == x * k') (mod n)`,
  INTEGER_TAC);;

let IVAL_WORD_NEG_ZX_SMALL = prove
 (`!r:int32. abs(ival r) <= &1664 ==> ival(word_neg(word_zx r:int16)) = --(ival r)`,
  REWRITE_TAC[INT_ABS_BOUNDS] THEN BITBLAST_TAC);;

let MULCACHE_COEFF_TAC =
  REWRITE_TAC[rv32_mlkem_mulcache_zetas] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_IWORD_CONV) THEN
  W(fun (asl,w) ->
     let pt = find_term (can (term_match [] `plantard c (word_sx (x:int16))`)) w in
     let c = rand(rator pt) and a = rand pt in
     let th = PLANTARD_CONST_RULE a c in
     MP_TAC th) THEN
  REWRITE_TAC[IVAL_WORD_SX_16_32] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IVAL_WORD_ZX_32_16_SMALL; IVAL_WORD_NEG_ZX_SMALL; INT_ABS_NEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BITREVERSE7_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MULCACHE_CONG_STEP th) ORELSE
                          MATCH_MP_TAC(MATCH_MP MULCACHE_CONG_STEP_NEG th)) THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV;;

let MULCACHE_EVEN_COEFF = prove
 (`!i. i < 64
     ==> !x:int16.
         (ival(word_zx(plantard (iword(EL i rv32_mlkem_mulcache_zetas))
                                (word_sx x)):int16) ==
          ival x * &17 pow (2 * bitreverse7 (2 * i) + 1)) (mod &3329) /\
         abs(ival(word_zx(plantard (iword(EL i rv32_mlkem_mulcache_zetas))
                                (word_sx x)):int16)) <= &1664`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN MULCACHE_COEFF_TAC);;

let IVAL_WORD_ZX_NEG_SMALL = prove
 (`!r:int32. abs(ival r) <= &1664 ==> ival(word_zx(word_neg r):int16) = --(ival r)`,
  REWRITE_TAC[INT_ABS_BOUNDS] THEN BITBLAST_TAC);;

let MULCACHE_COEFF_TAC' =
  REWRITE_TAC[rv32_mlkem_mulcache_zetas] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_IWORD_CONV) THEN
  W(fun (asl,w) ->
     let pt = find_term (can (term_match [] `plantard c (word_sx (x:int16))`)) w in
     let c = rand(rator pt) and a = rand pt in
     let th = PLANTARD_CONST_RULE a c in
     MP_TAC th) THEN
  REWRITE_TAC[IVAL_WORD_SX_16_32] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IVAL_WORD_ZX_NEG_SMALL; INT_ABS_NEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BITREVERSE7_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MULCACHE_CONG_STEP_NEG th)) THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV;;

let MULCACHE_ODD_COEFF = prove
 (`!i. i < 64
     ==> !x:int16.
         (ival(word_zx(word_neg(plantard (iword(EL i rv32_mlkem_mulcache_zetas))
                                (word_sx x))):int16) ==
          ival x * &17 pow (2 * bitreverse7 (2 * i + 1) + 1)) (mod &3329) /\
         abs(ival(word_zx(word_neg(plantard (iword(EL i rv32_mlkem_mulcache_zetas))
                                (word_sx x))):int16)) <= &1664`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN MULCACHE_COEFF_TAC');;

let mlkem_rv32_mulcache_even = define
 `mlkem_rv32_mulcache_even (j:num) (x:int16):int16 =
    word_zx(plantard (iword(EL j rv32_mlkem_mulcache_zetas)) (word_sx x))`;;

let mlkem_rv32_mulcache_odd = define
 `mlkem_rv32_mulcache_odd (j:num) (x:int16):int16 =
    word_zx(word_neg(plantard (iword(EL j rv32_mlkem_mulcache_zetas))
                              (word_sx x)))`;;

let MULCACHE_SPEC_LEMMA = prove
 (`!x:num->int16. !j. j < 64
     ==> (let zi = mlkem_rv32_mulcache_even j (x(4 * j + 1)) in
          (ival zi == mulcache (ival o x) (2 * j)) (mod &3329) /\
          abs(ival zi) <= &3328) /\
         (let zi = mlkem_rv32_mulcache_odd j (x(4 * j + 3)) in
          (ival zi == mulcache (ival o x) (2 * j + 1)) (mod &3329) /\
          abs(ival zi) <= &3328)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[mlkem_rv32_mulcache_even; mlkem_rv32_mulcache_odd; mulcache; o_THM] THEN
  REWRITE_TAC[ARITH_RULE `2 * (2 * j) + 1 = 4 * j + 1`;
              ARITH_RULE `2 * (2 * j + 1) + 1 = 4 * j + 3`; INT_CONG_RREM] THEN
  MP_TAC(SPEC `j:num` MULCACHE_EVEN_COEFF) THEN
  MP_TAC(SPEC `j:num` MULCACHE_ODD_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(x:num->int16)(4 * j + 3)`) THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `(x:num->int16)(4 * j + 1)`) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let MLKEM_POLY_MULCACHE_COMPUTE_CORE_EXACT = prove
 (`!dst src z:int32. !x:num->int16. !pc:num.
    aligned 2 dst /\ aligned 2 src /\ aligned 4 z /\
    nonoverlapping ((word pc):int32,LENGTH mlkem_poly_mulcache_compute_mc)
                   (dst,256) /\
    nonoverlapping (dst,256) (src,512) /\
    nonoverlapping (dst,256) (z,256)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) mlkem_poly_mulcache_compute_mc /\
           read PC s = word pc /\
           C_ARGUMENTS [dst; src; z] s /\
           (!i. i < 256 ==>
             read(memory :> bytes16(word_add src (word(2 * i)))) s = x i) /\
           (!i. i < 64 ==>
             read(memory :> bytes32(word_add z (word(4 * i)))) s =
             iword(EL i rv32_mlkem_mulcache_zetas)))
      (\s. read PC s = word (pc + 80) /\
           !j. j < 64 ==>
             read(memory :> bytes16(word_add dst (word(4 * j)))) s =
             mlkem_rv32_mulcache_even j (x(4 * j + 1)) /\
             read(memory :> bytes16(word_add dst (word(4 * j + 2)))) s =
             mlkem_rv32_mulcache_odd j (x(4 * j + 3)))
      (MAYCHANGE [PC; T0; T3; A0; A1; A2; A3; A4; A5] ,,
       MAYCHANGE [memory :> bytes(dst,256)] ,,
       MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`dst:int32`; `src:int32`; `z:int32`; `x:num->int16`; `pc:num`] THEN
  REWRITE_TAC[fst MLKEM_POLY_MULCACHE_COMPUTE_EXEC; C_ARGUMENTS] THEN
  REPEAT STRIP_TAC THEN
  ENSURES_WHILE_UP_TAC `64` `pc + 8` `pc + 76`
   `\i s.
      read T0 s = word 218169344 /\
      read T3 s = word_add src (word 512) /\
      read A0 s = word_add dst (word (4 * i)) /\
      read A1 s = word_add src (word (8 * i)) /\
      read A2 s = word_add z (word (4 * i)) /\
      (!j. j < 256 ==>
           read(memory :> bytes16(word_add src (word(2 * j)))) s = x j) /\
      (!j. j < 64 ==>
           read(memory :> bytes32(word_add z (word(4 * j)))) s =
           iword(EL j rv32_mlkem_mulcache_zetas)) /\
      (!j. j < i ==>
           read(memory :> bytes16(word_add dst (word(4 * j)))) s =
           mlkem_rv32_mulcache_even j (x(4 * j + 1)) /\
           read(memory :> bytes16(word_add dst (word(4 * j + 2)))) s =
           mlkem_rv32_mulcache_odd j (x(4 * j + 3)))` THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN
    RISCV_STEPS_TAC MLKEM_POLY_MULCACHE_COMPUTE_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_ADD_0; MULT_CLAUSES; LT];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 4 (word_add z (word (4 * i)):int32) /\
                  aligned 2 (word_add src (word (8 * i)):int32) /\
                  aligned 2 (word_add dst (word (4 * i)):int32)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALIGNED_WORD_ADD_EQ; ALIGNED_WORD; DIMINDEX_32] THEN
      REPEAT CONJ_TAC THEN
      ((MATCH_MP_TAC DIVIDES_RMUL THEN CONV_TAC NUM_DIVIDES_CONV) ORELSE
       CONV_TAC NUM_DIVIDES_CONV);
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN
     `read(memory :> bytes32(word_add z (word(4 * i)))) s0 =
        iword(EL i rv32_mlkem_mulcache_zetas) /\
      read(memory :> bytes16(word_add src (word(8 * i + 2)))) s0 =
        x(4 * i + 1) /\
      read(memory :> bytes16(word_add src (word(8 * i + 6)))) s0 =
        x(4 * i + 3)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `8 * i + 2 = 2 * (4 * i + 1)`;
                  ARITH_RULE `8 * i + 6 = 2 * (4 * i + 3)`] THEN
      REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `i < 64` THEN ARITH_TAC;
      ALL_TAC] THEN
    RISCV_STEPS_TAC MLKEM_POLY_MULCACHE_COMPUTE_EXEC (1--17) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC WORD_RULE; CONV_TAC WORD_RULE; CONV_TAC WORD_RULE; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN
    REWRITE_TAC[ARITH_RULE `j < i + 1 <=> j < i \/ j = i`] THEN
    STRIP_TAC THENL
     [ASM_SIMP_TAC[];
      FIRST_X_ASSUM SUBST1_TAC THEN
      ASM_REWRITE_TAC[mlkem_rv32_mulcache_even; mlkem_rv32_mulcache_odd;
                      plantard; riscv_mulh; WORD_SUB_LZERO] THEN
      CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN ASM_REWRITE_TAC[WORD_SUB_LZERO]];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    RISCV_STEPS_TAC MLKEM_POLY_MULCACHE_COMPUTE_EXEC [1] THEN
    SUBGOAL_THEN `~(word_add src (word (8 * i)):int32 = word_add src (word 512))`
    ASSUME_TAC THENL
     [REWRITE_TAC[WORD_RULE
        `word_add a (word x):int32 = word_add a (word y) <=>
         (word x:int32) = word y`; WORD_EQ; DIMINDEX_32; CONG] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `8 * i < 4294967296` ASSUME_TAC THENL
       [UNDISCH_TAC `i:num < 64` THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[MOD_LT] THEN UNDISCH_TAC `i:num < 64` THEN ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ENSURES_INIT_TAC "s0" THEN
    RISCV_STEPS_TAC MLKEM_POLY_MULCACHE_COMPUTE_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let MLKEM_POLY_MULCACHE_COMPUTE_CORE_CORRECT = prove
 (`!dst src z:int32. !x:num->int16. !pc:num.
    aligned 2 dst /\ aligned 2 src /\ aligned 4 z /\
    nonoverlapping ((word pc):int32,LENGTH mlkem_poly_mulcache_compute_mc)
                   (dst,256) /\
    nonoverlapping (dst,256) (src,512) /\
    nonoverlapping (dst,256) (z,256)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) mlkem_poly_mulcache_compute_mc /\
           read PC s = word pc /\
           C_ARGUMENTS [dst; src; z] s /\
           (!i. i < 256 ==>
             read(memory :> bytes16(word_add src (word(2 * i)))) s = x i) /\
           (!i. i < 64 ==>
             read(memory :> bytes32(word_add z (word(4 * i)))) s =
             iword(EL i rv32_mlkem_mulcache_zetas)))
      (\s. read PC s = word (pc + 80) /\
           !i. i < 128 ==>
             let zi = read(memory :> bytes16(word_add dst (word(2 * i)))) s in
             (ival zi == mulcache (ival o x) i) (mod &3329) /\
             abs(ival zi) <= &3328)
      (MAYCHANGE [PC; T0; T3; A0; A1; A2; A3; A4; A5] ,,
       MAYCHANGE [memory :> bytes(dst,256)] ,,
       MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`dst:int32`; `src:int32`; `z:int32`; `x:num->int16`; `pc:num`]
    MLKEM_POLY_MULCACHE_COMPUTE_CORE_EXACT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  X_GEN_TAC `s:riscvstate` THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "out")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)
   (SPEC `i:num` EVEN_OR_ODD |> REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS]) THENL
   [SUBGOAL_THEN `j < 64` ASSUME_TAC THENL
     [UNDISCH_TAC `2 * j < 128` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `2 * 2 * j = 4 * j`] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    USE_THEN "out" (fun th -> REWRITE_TAC[MP (SPEC `j:num` th) (ASSUME `j < 64`)]) THEN
    MP_TAC(SPECL [`x:num->int16`; `j:num`] MULCACHE_SPEC_LEMMA) THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `j < 64` ASSUME_TAC THENL
     [UNDISCH_TAC `SUC(2 * j) < 128` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `2 * SUC(2 * j) = 4 * j + 2`;
                ARITH_RULE `SUC(2 * j) = 2 * j + 1`] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    USE_THEN "out" (fun th -> REWRITE_TAC[MP (SPEC `j:num` th) (ASSUME `j < 64`)]) THEN
    MP_TAC(SPECL [`x:num->int16`; `j:num`] MULCACHE_SPEC_LEMMA) THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_SIMP_TAC[]]);;

(* NOTE: This must be kept in sync with the CBMC specification
 * in mlkem/src/native/rv32im/src/arith_native_rv32im.h *)

let MLKEM_POLY_MULCACHE_COMPUTE_SUBROUTINE_CORRECT = prove
 (`!dst src z:int32. !x:num->int16. !pc:num. !returnaddress:int32.
    aligned 2 dst /\ aligned 2 src /\ aligned 4 z /\
    aligned 4 returnaddress /\
    nonoverlapping ((word pc):int32,LENGTH mlkem_poly_mulcache_compute_mc)
                   (dst,256) /\
    nonoverlapping (dst,256) (src,512) /\
    nonoverlapping (dst,256) (z,256)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) mlkem_poly_mulcache_compute_mc /\
           read PC s = word pc /\
           read RA s = returnaddress /\
           C_ARGUMENTS [dst; src; z] s /\
           (!i. i < 256 ==>
             read(memory :> bytes16(word_add src (word(2 * i)))) s = x i) /\
           (!i. i < 64 ==>
             read(memory :> bytes32(word_add z (word(4 * i)))) s =
             iword(EL i rv32_mlkem_mulcache_zetas)))
      (\s. read PC s = returnaddress /\
           !i. i < 128 ==>
             let zi = read(memory :> bytes16(word_add dst (word(2 * i)))) s in
             (ival zi == mulcache (ival o x) i) (mod &3329) /\
             abs(ival zi) <= &3328)
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(dst,256)])`,
  REWRITE_TAC[fst MLKEM_POLY_MULCACHE_COMPUTE_EXEC] THEN
  RISCV_ADD_RETURN_NOSTACK_TAC MLKEM_POLY_MULCACHE_COMPUTE_EXEC
    (REWRITE_RULE[fst MLKEM_POLY_MULCACHE_COMPUTE_EXEC]
      MLKEM_POLY_MULCACHE_COMPUTE_CORE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory-safety proof.                                    *)
(*                                                                           *)
(* We assume that RV32 MUL and MULH have operand-independent latency. The    *)
(* model therefore emits no microarchitectural timing event for them.        *)
(* ------------------------------------------------------------------------- *)

needs "s2n_bignum/riscv/proofs/consttime.ml";;
needs "mlkem_native/riscv32/proofs/consttime_aux.ml";;

let mlkem_poly_mulcache_compute_rv32im_signature =
  ([("dst","int16_t[static 128]","false");
    ("src","int16_t[static 256]","true");
    ("z","int32_t[static 64]","true")],
   "void",
   [("src","256",2); ("z","64",4)],
   [("dst","128",2)],
   []);;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    mlkem_poly_mulcache_compute_rv32im_signature
    MLKEM_POLY_MULCACHE_COMPUTE_SUBROUTINE_CORRECT
    MLKEM_POLY_MULCACHE_COMPUTE_EXEC;;

let MLKEM_POLY_MULCACHE_COMPUTE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
     forall e dst src z pc returnaddress.
       aligned 2 dst /\
       aligned 2 src /\
       aligned 4 z /\
       aligned 4 returnaddress /\
       nonoverlapping (word pc,LENGTH mlkem_poly_mulcache_compute_mc)
                      (dst,256) /\
       nonoverlapping (dst,256) (src,512) /\
       nonoverlapping (dst,256) (z,256)
       ==> ensures riscv
           (\s. aligned_bytes_loaded s (word pc)
                  mlkem_poly_mulcache_compute_mc /\
                read PC s = word pc /\
                read RA s = returnaddress /\
                C_ARGUMENTS [dst; src; z] s /\
                read events s = e)
           (\s. read PC s = returnaddress /\
                exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events src z dst pc returnaddress /\
                  memaccess_inbounds e2 [src,512; z,256; dst,256] [dst,256])
           (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
    MLKEM_POLY_MULCACHE_COMPUTE_EXEC);;
