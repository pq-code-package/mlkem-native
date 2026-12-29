(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Base multiplication with accumulation of length-4 polynomial vectors.      *)
(* ========================================================================= *)

(* This file proves that the RV32 routine computes the scalar
   product of two length-4 polynomial vectors in NTT domain, using the
   multiplication cache of the second operand, followed by the scaling by
   2^-16 of the C reference's Montgomery reduction.
   `MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_CORE_CORRECT` proves the result for the main loop.
   `MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_SUBROUTINE_CORRECT` proves the same result for a normal call to the
   complete function: it starts at the function entry, returns to the
   caller, restores the stack pointer, and preserves the required registers.
   `MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_SUBROUTINE_SAFE` proves that the function accesses only the
   permitted memory and that its instruction and memory-access trace does
   not depend on the coefficients.

   The trace theorem assumes that RV32 `MUL` and `MULH` have
   operand-independent latency. The model therefore emits no
   microarchitectural timing event for either instruction. *)

needs "s2n_bignum/riscv/proofs/base.ml";;

(**** print_literal_from_elf "riscv32/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k4_rv32im_asm.o";;
 ****)

let mlkem_polyvec_basemul_acc_montgomery_cached_k4_mc = define_assert_from_elf
  "mlkem_polyvec_basemul_acc_montgomery_cached_k4_mc"
  "riscv32/mlkem/mlkem_polyvec_basemul_acc_montgomery_cached_k4_rv32im_asm.o"
(*** BYTECODE START ***)
[
  0xff010113;       (* riscv_ADDI SP SP (word 4294967280) *)
  0x00812023;       (* riscv_SW S0 SP (word 0) *)
  0x00912223;       (* riscv_SW S1 SP (word 4) *)
  0x000012b7;       (* riscv_LUI T0 (word 4096) *)
  0xd0128293;       (* riscv_ADDI T0 T0 (word 4294966529) *)
  0x0a900413;       (* riscv_ADDI S0 ZERO (word 169) *)
  0x0cff04b7;       (* riscv_LUI S1 (word 218038272) *)
  0x01448493;       (* riscv_ADDI S1 S1 (word 20) *)
  0x20050e13;       (* riscv_ADDI T3 A0 (word 512) *)
  0x00000713;       (* riscv_ADDI A4 ZERO (word 0) *)
  0x00000793;       (* riscv_ADDI A5 ZERO (word 0) *)
  0x00059803;       (* riscv_LH A6 A1 (word 0) *)
  0x00259883;       (* riscv_LH A7 A1 (word 2) *)
  0x00061303;       (* riscv_LH T1 A2 (word 0) *)
  0x00261383;       (* riscv_LH T2 A2 (word 2) *)
  0x00069e83;       (* riscv_LH T4 A3 (word 0) *)
  0x02680f33;       (* riscv_MUL T5 A6 T1 *)
  0x01e70733;       (* riscv_ADD A4 A4 T5 *)
  0x03d88f33;       (* riscv_MUL T5 A7 T4 *)
  0x01e70733;       (* riscv_ADD A4 A4 T5 *)
  0x02780f33;       (* riscv_MUL T5 A6 T2 *)
  0x01e787b3;       (* riscv_ADD A5 A5 T5 *)
  0x02688f33;       (* riscv_MUL T5 A7 T1 *)
  0x01e787b3;       (* riscv_ADD A5 A5 T5 *)
  0x20059803;       (* riscv_LH A6 A1 (word 512) *)
  0x20259883;       (* riscv_LH A7 A1 (word 514) *)
  0x20061303;       (* riscv_LH T1 A2 (word 512) *)
  0x20261383;       (* riscv_LH T2 A2 (word 514) *)
  0x10069e83;       (* riscv_LH T4 A3 (word 256) *)
  0x02680f33;       (* riscv_MUL T5 A6 T1 *)
  0x01e70733;       (* riscv_ADD A4 A4 T5 *)
  0x03d88f33;       (* riscv_MUL T5 A7 T4 *)
  0x01e70733;       (* riscv_ADD A4 A4 T5 *)
  0x02780f33;       (* riscv_MUL T5 A6 T2 *)
  0x01e787b3;       (* riscv_ADD A5 A5 T5 *)
  0x02688f33;       (* riscv_MUL T5 A7 T1 *)
  0x01e787b3;       (* riscv_ADD A5 A5 T5 *)
  0x40059803;       (* riscv_LH A6 A1 (word 1024) *)
  0x40259883;       (* riscv_LH A7 A1 (word 1026) *)
  0x40061303;       (* riscv_LH T1 A2 (word 1024) *)
  0x40261383;       (* riscv_LH T2 A2 (word 1026) *)
  0x20069e83;       (* riscv_LH T4 A3 (word 512) *)
  0x02680f33;       (* riscv_MUL T5 A6 T1 *)
  0x01e70733;       (* riscv_ADD A4 A4 T5 *)
  0x03d88f33;       (* riscv_MUL T5 A7 T4 *)
  0x01e70733;       (* riscv_ADD A4 A4 T5 *)
  0x02780f33;       (* riscv_MUL T5 A6 T2 *)
  0x01e787b3;       (* riscv_ADD A5 A5 T5 *)
  0x02688f33;       (* riscv_MUL T5 A7 T1 *)
  0x01e787b3;       (* riscv_ADD A5 A5 T5 *)
  0x60059803;       (* riscv_LH A6 A1 (word 1536) *)
  0x60259883;       (* riscv_LH A7 A1 (word 1538) *)
  0x60061303;       (* riscv_LH T1 A2 (word 1536) *)
  0x60261383;       (* riscv_LH T2 A2 (word 1538) *)
  0x30069e83;       (* riscv_LH T4 A3 (word 768) *)
  0x02680f33;       (* riscv_MUL T5 A6 T1 *)
  0x01e70733;       (* riscv_ADD A4 A4 T5 *)
  0x03d88f33;       (* riscv_MUL T5 A7 T4 *)
  0x01e70733;       (* riscv_ADD A4 A4 T5 *)
  0x02780f33;       (* riscv_MUL T5 A6 T2 *)
  0x01e787b3;       (* riscv_ADD A5 A5 T5 *)
  0x02688f33;       (* riscv_MUL T5 A7 T1 *)
  0x01e787b3;       (* riscv_ADD A5 A5 T5 *)
  0x02971f33;       (* riscv_MULH T5 A4 S1 *)
  0x02870fb3;       (* riscv_MUL T6 A4 S0 *)
  0x025f0f33;       (* riscv_MUL T5 T5 T0 *)
  0x41ef8fb3;       (* riscv_SUB T6 T6 T5 *)
  0x01f51023;       (* riscv_SH T6 A0 (word 0) *)
  0x02979f33;       (* riscv_MULH T5 A5 S1 *)
  0x02878fb3;       (* riscv_MUL T6 A5 S0 *)
  0x025f0f33;       (* riscv_MUL T5 T5 T0 *)
  0x41ef8fb3;       (* riscv_SUB T6 T6 T5 *)
  0x01f51123;       (* riscv_SH T6 A0 (word 2) *)
  0x00458593;       (* riscv_ADDI A1 A1 (word 4) *)
  0x00460613;       (* riscv_ADDI A2 A2 (word 4) *)
  0x00268693;       (* riscv_ADDI A3 A3 (word 2) *)
  0x00450513;       (* riscv_ADDI A0 A0 (word 4) *)
  0xefc518e3;       (* riscv_BNE A0 T3 (word 4294967024) *)
  0x00012403;       (* riscv_LW S0 SP (word 0) *)
  0x00412483;       (* riscv_LW S1 SP (word 4) *)
  0x01010113;       (* riscv_ADDI SP SP (word 16) *)
  0x00008067       (* riscv_JALR ZERO RA (word 0) *)
];;
(*** BYTECODE END ***)

let MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_EXEC = RISCV_MK_EXEC_RULE mlkem_polyvec_basemul_acc_montgomery_cached_k4_mc;;

needs "mlkem_native/riscv32/proofs/mlkem_specs_aux.ml";;

(* Proof outline:

   1. The checked bytecode above fixes the exact instructions being proved.
   2. `MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_CORE_EXACT` follows the 128-iteration loop and proves the exact
      words written to the output: a Barrett multiplication by
      169 = 2^-16 mod q of the 32-bit sums of products.
   3. Under the input bound |x| <= 2^12 of the native contract, the sums are
      exact and below 2^30, so `BARRETT169_CONG` gives the congruence with the
      `basemul4_even` and `basemul4_odd` specifications.
   4. The subroutine theorems add the stack frame and the return. *)

let pmull = define
 `pmull (x0: int) (x1 : int) (y0 : int) (y1 : int) = x1 * y1 + x0 * y0`;;

let pmull_acc4 = define
 `pmull_acc4 (x00:int) (x01:int) (y00:int) (y01:int) (x10:int) (x11:int) (y10:int) (y11:int) (x20:int) (x21:int) (y20:int) (y21:int) (x30:int) (x31:int) (y30:int) (y31:int) =
    pmull x30 x31 y30 y31 + pmull x20 x21 y20 y21 + pmull x10 x11 y10 y11 + pmull x00 x01 y00 y01`;;

let pmul_acc4 = define
 `pmul_acc4 (x00:int) (x01:int) (y00:int) (y01:int) (x10:int) (x11:int) (y10:int) (y11:int) (x20:int) (x21:int) (y20:int) (y21:int) (x30:int) (x31:int) (y30:int) (y31:int) =
    (&(inverse_mod 3329 65536) *
     pmull_acc4 x00 x01 y00 y01 x10 x11 y10 y11 x20 x21 y20 y21 x30 x31 y30 y31) rem &3329`;;

let basemul4_even = define
 `basemul4_even x0 y0 y0t x1 y1 y1t x2 y2 y2t x3 y3 y3t = \i.
    pmul_acc4 (x0 (2 * i)) (x0 (2 * i + 1)) (y0 (2 * i)) (y0t i) (x1 (2 * i)) (x1 (2 * i + 1)) (y1 (2 * i)) (y1t i) (x2 (2 * i)) (x2 (2 * i + 1)) (y2 (2 * i)) (y2t i) (x3 (2 * i)) (x3 (2 * i + 1)) (y3 (2 * i)) (y3t i)`;;

let basemul4_odd = define
 `basemul4_odd x0 y0 x1 y1 x2 y2 x3 y3 = \i.
    pmul_acc4 (x0 (2 * i)) (x0 (2 * i + 1)) (y0 (2 * i + 1)) (y0 (2 * i)) (x1 (2 * i)) (x1 (2 * i + 1)) (y1 (2 * i + 1)) (y1 (2 * i)) (x2 (2 * i)) (x2 (2 * i + 1)) (y2 (2 * i + 1)) (y2 (2 * i)) (x3 (2 * i)) (x3 (2 * i + 1)) (y3 (2 * i + 1)) (y3 (2 * i))`;;

let mlkem_rv32_basemul_k4_even = define
 `mlkem_rv32_basemul_k4_even (x0:num->int16) y0 y0t (x1:num->int16) y1 y1t (x2:num->int16) y2 y2t (x3:num->int16) y3 y3t (i:num):int16 =
    word_zx(barrett169(iword(
          ival(x0(2 * i)) * ival(y0(2 * i)) + ival(x0(2 * i + 1)) * ival(y0t i) +
          ival(x1(2 * i)) * ival(y1(2 * i)) + ival(x1(2 * i + 1)) * ival(y1t i) +
          ival(x2(2 * i)) * ival(y2(2 * i)) + ival(x2(2 * i + 1)) * ival(y2t i) +
          ival(x3(2 * i)) * ival(y3(2 * i)) + ival(x3(2 * i + 1)) * ival(y3t i)):int32))`;;

let mlkem_rv32_basemul_k4_odd = define
 `mlkem_rv32_basemul_k4_odd (x0:num->int16) y0 y0t (x1:num->int16) y1 y1t (x2:num->int16) y2 y2t (x3:num->int16) y3 y3t (i:num):int16 =
    word_zx(barrett169(iword(
          ival(x0(2 * i)) * ival(y0(2 * i + 1)) + ival(x0(2 * i + 1)) * ival(y0(2 * i)) +
          ival(x1(2 * i)) * ival(y1(2 * i + 1)) + ival(x1(2 * i + 1)) * ival(y1(2 * i)) +
          ival(x2(2 * i)) * ival(y2(2 * i + 1)) + ival(x2(2 * i + 1)) * ival(y2(2 * i)) +
          ival(x3(2 * i)) * ival(y3(2 * i + 1)) + ival(x3(2 * i + 1)) * ival(y3(2 * i))):int32))`;;

let MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_CORE_EXACT = prove
 (`!dst a b c:int32. !x0 y0 y0t x1 y1 y1t x2 y2 y2t x3 y3 y3t:num->int16. !pc:num.
    aligned 2 dst /\ aligned 2 a /\ aligned 2 b /\ aligned 2 c /\
    nonoverlapping ((word pc):int32,LENGTH mlkem_polyvec_basemul_acc_montgomery_cached_k4_mc) (dst,512) /\
    nonoverlapping (dst,512) (a,2048) /\
    nonoverlapping (dst,512) (b,2048) /\
    nonoverlapping (dst,512) (c,1024)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) mlkem_polyvec_basemul_acc_montgomery_cached_k4_mc /\
           read PC s = word (pc + 12) /\
           C_ARGUMENTS [dst; a; b; c] s /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2 * i)))) s = x0 i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add b (word(2 * i)))) s = y0 i) /\
           (!i. i < 128 ==> read(memory :> bytes16(word_add c (word(2 * i)))) s = y0t i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(512 + 2 * i)))) s = x1 i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add b (word(512 + 2 * i)))) s = y1 i) /\
           (!i. i < 128 ==> read(memory :> bytes16(word_add c (word(256 + 2 * i)))) s = y1t i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(1024 + 2 * i)))) s = x2 i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add b (word(1024 + 2 * i)))) s = y2 i) /\
           (!i. i < 128 ==> read(memory :> bytes16(word_add c (word(512 + 2 * i)))) s = y2t i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(1536 + 2 * i)))) s = x3 i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add b (word(1536 + 2 * i)))) s = y3 i) /\
           (!i. i < 128 ==> read(memory :> bytes16(word_add c (word(768 + 2 * i)))) s = y3t i))
      (\s. read PC s = word (pc + 312) /\
           !i. i < 128 ==>
             read(memory :> bytes16(word_add dst (word(4 * i)))) s =
             mlkem_rv32_basemul_k4_even x0 y0 y0t x1 y1 y1t x2 y2 y2t x3 y3 y3t i /\
             read(memory :> bytes16(word_add dst (word(4 * i + 2)))) s =
             mlkem_rv32_basemul_k4_odd x0 y0 y0t x1 y1 y1t x2 y2 y2t x3 y3 y3t i)
      (MAYCHANGE [PC; S0; S1; T0; T1; T2; T3; T4; T5; T6; A0; A1; A2; A3; A4; A5; A6; A7] ,,
       MAYCHANGE [memory :> bytes(dst,512)] ,,
       MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`dst:int32`; `a:int32`; `b:int32`; `c:int32`; `x0:num->int16`; `y0:num->int16`; `y0t:num->int16`; `x1:num->int16`; `y1:num->int16`; `y1t:num->int16`; `x2:num->int16`; `y2:num->int16`; `y2t:num->int16`; `x3:num->int16`; `y3:num->int16`; `y3t:num->int16`; `pc:num`] THEN
  REWRITE_TAC[fst MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_EXEC; C_ARGUMENTS] THEN
  REPEAT STRIP_TAC THEN
  ENSURES_WHILE_UP_TAC `128` `pc + 36` `pc + 308`
   `\i s.
      read T0 s = word 3329 /\
      read S0 s = word 169 /\
      read S1 s = word 218038292 /\
      read T3 s = word_add dst (word 512) /\
      read A0 s = word_add dst (word (4 * i)) /\
      read A1 s = word_add a (word (4 * i)) /\
      read A2 s = word_add b (word (4 * i)) /\
      read A3 s = word_add c (word (2 * i)) /\
      (!j. j < 256 ==> read(memory :> bytes16(word_add a (word(2 * j)))) s = x0 j) /\
      (!j. j < 256 ==> read(memory :> bytes16(word_add b (word(2 * j)))) s = y0 j) /\
      (!j. j < 128 ==> read(memory :> bytes16(word_add c (word(2 * j)))) s = y0t j) /\
      (!j. j < 256 ==> read(memory :> bytes16(word_add a (word(512 + 2 * j)))) s = x1 j) /\
      (!j. j < 256 ==> read(memory :> bytes16(word_add b (word(512 + 2 * j)))) s = y1 j) /\
      (!j. j < 128 ==> read(memory :> bytes16(word_add c (word(256 + 2 * j)))) s = y1t j) /\
      (!j. j < 256 ==> read(memory :> bytes16(word_add a (word(1024 + 2 * j)))) s = x2 j) /\
      (!j. j < 256 ==> read(memory :> bytes16(word_add b (word(1024 + 2 * j)))) s = y2 j) /\
      (!j. j < 128 ==> read(memory :> bytes16(word_add c (word(512 + 2 * j)))) s = y2t j) /\
      (!j. j < 256 ==> read(memory :> bytes16(word_add a (word(1536 + 2 * j)))) s = x3 j) /\
      (!j. j < 256 ==> read(memory :> bytes16(word_add b (word(1536 + 2 * j)))) s = y3 j) /\
      (!j. j < 128 ==> read(memory :> bytes16(word_add c (word(768 + 2 * j)))) s = y3t j) /\
      (!j. j < i ==>
           read(memory :> bytes16(word_add dst (word(4 * j)))) s =
           mlkem_rv32_basemul_k4_even x0 y0 y0t x1 y1 y1t x2 y2 y2t x3 y3 y3t j /\
           read(memory :> bytes16(word_add dst (word(4 * j + 2)))) s =
           mlkem_rv32_basemul_k4_odd x0 y0 y0t x1 y1 y1t x2 y2 y2t x3 y3 y3t j)` THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN
    RISCV_STEPS_TAC MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_EXEC (1--6) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_ADD_0; MULT_CLAUSES; LT];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 2 (word_add a (word (4 * i)):int32) /\
                  aligned 2 (word_add b (word (4 * i)):int32) /\
                  aligned 2 (word_add c (word (2 * i)):int32) /\
                  aligned 2 (word_add dst (word (4 * i)):int32)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALIGNED_WORD_ADD_EQ; ALIGNED_WORD; DIMINDEX_32] THEN
      REPEAT CONJ_TAC THEN
      ((MATCH_MP_TAC DIVIDES_RMUL THEN CONV_TAC NUM_DIVIDES_CONV) ORELSE
       CONV_TAC NUM_DIVIDES_CONV);
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN
     `read(memory :> bytes16(word_add a (word(4 * i)))) s0 = x0(2 * i) /\
      read(memory :> bytes16(word_add a (word(4 * i + 2)))) s0 = x0(2 * i + 1) /\
      read(memory :> bytes16(word_add b (word(4 * i)))) s0 = y0(2 * i) /\
      read(memory :> bytes16(word_add b (word(4 * i + 2)))) s0 = y0(2 * i + 1) /\
      read(memory :> bytes16(word_add c (word(2 * i)))) s0 = y0t i /\
      read(memory :> bytes16(word_add a (word(4 * i + 512)))) s0 = x1(2 * i) /\
      read(memory :> bytes16(word_add a (word(4 * i + 514)))) s0 = x1(2 * i + 1) /\
      read(memory :> bytes16(word_add b (word(4 * i + 512)))) s0 = y1(2 * i) /\
      read(memory :> bytes16(word_add b (word(4 * i + 514)))) s0 = y1(2 * i + 1) /\
      read(memory :> bytes16(word_add c (word(2 * i + 256)))) s0 = y1t i /\
      read(memory :> bytes16(word_add a (word(4 * i + 1024)))) s0 = x2(2 * i) /\
      read(memory :> bytes16(word_add a (word(4 * i + 1026)))) s0 = x2(2 * i + 1) /\
      read(memory :> bytes16(word_add b (word(4 * i + 1024)))) s0 = y2(2 * i) /\
      read(memory :> bytes16(word_add b (word(4 * i + 1026)))) s0 = y2(2 * i + 1) /\
      read(memory :> bytes16(word_add c (word(2 * i + 512)))) s0 = y2t i /\
      read(memory :> bytes16(word_add a (word(4 * i + 1536)))) s0 = x3(2 * i) /\
      read(memory :> bytes16(word_add a (word(4 * i + 1538)))) s0 = x3(2 * i + 1) /\
      read(memory :> bytes16(word_add b (word(4 * i + 1536)))) s0 = y3(2 * i) /\
      read(memory :> bytes16(word_add b (word(4 * i + 1538)))) s0 = y3(2 * i + 1) /\
      read(memory :> bytes16(word_add c (word(2 * i + 768)))) s0 = y3t i`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `4 * i = 2 * (2 * i)`;
                  ARITH_RULE `4 * i + 2 = 2 * (2 * i + 1)`;
                  ARITH_RULE `4 * i = 2 * (2 * i)`;
                  ARITH_RULE `4 * i + 2 = 2 * (2 * i + 1)`;
                  ARITH_RULE `4 * i + 512 = 512 + 2 * (2 * i)`;
                  ARITH_RULE `4 * i + 514 = 512 + 2 * (2 * i + 1)`;
                  ARITH_RULE `4 * i + 512 = 512 + 2 * (2 * i)`;
                  ARITH_RULE `4 * i + 514 = 512 + 2 * (2 * i + 1)`;
                  ARITH_RULE `2 * i + 256 = 256 + 2 * i`;
                  ARITH_RULE `4 * i + 1024 = 1024 + 2 * (2 * i)`;
                  ARITH_RULE `4 * i + 1026 = 1024 + 2 * (2 * i + 1)`;
                  ARITH_RULE `4 * i + 1024 = 1024 + 2 * (2 * i)`;
                  ARITH_RULE `4 * i + 1026 = 1024 + 2 * (2 * i + 1)`;
                  ARITH_RULE `2 * i + 512 = 512 + 2 * i`;
                  ARITH_RULE `4 * i + 1536 = 1536 + 2 * (2 * i)`;
                  ARITH_RULE `4 * i + 1538 = 1536 + 2 * (2 * i + 1)`;
                  ARITH_RULE `4 * i + 1536 = 1536 + 2 * (2 * i)`;
                  ARITH_RULE `4 * i + 1538 = 1536 + 2 * (2 * i + 1)`;
                  ARITH_RULE `2 * i + 768 = 768 + 2 * i`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `i < 128` THEN ARITH_TAC;
      ALL_TAC] THEN

    RISCV_STEPS_TAC MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_EXEC (1--68) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC WORD_RULE; CONV_TAC WORD_RULE; CONV_TAC WORD_RULE;
      CONV_TAC WORD_RULE; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN
    REWRITE_TAC[ARITH_RULE `j < i + 1 <=> j < i \/ j = i`] THEN
    STRIP_TAC THENL
     [ASM_SIMP_TAC[];
      FIRST_X_ASSUM SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[mlkem_rv32_basemul_k4_even; mlkem_rv32_basemul_k4_odd; barrett169; riscv_mulh;
                  IWORD_INT_ADD; IWORD_INT_MUL; GSYM word_sx; WORD_ADD_ASSOC] THEN
      CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    RISCV_STEPS_TAC MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_EXEC [1] THEN
    SUBGOAL_THEN `~(word_add dst (word (4 * i)):int32 = word_add dst (word 512))`
    ASSUME_TAC THENL
     [REWRITE_TAC[WORD_RULE
        `word_add a (word x):int32 = word_add a (word y) <=>
         (word x:int32) = word y`; WORD_EQ; DIMINDEX_32; CONG] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `4 * i < 4294967296` ASSUME_TAC THENL
       [UNDISCH_TAC `i:num < 128` THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[MOD_LT] THEN UNDISCH_TAC `i:num < 128` THEN ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ENSURES_INIT_TAC "s0" THEN
    RISCV_STEPS_TAC MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_CORE_CORRECT = prove
 (`!dst a b c:int32. !x0 y0 y0t x1 y1 y1t x2 y2 y2t x3 y3 y3t:num->int16. !pc:num.
    aligned 2 dst /\ aligned 2 a /\ aligned 2 b /\ aligned 2 c /\
    nonoverlapping ((word pc):int32,LENGTH mlkem_polyvec_basemul_acc_montgomery_cached_k4_mc) (dst,512) /\
    nonoverlapping (dst,512) (a,2048) /\
    nonoverlapping (dst,512) (b,2048) /\
    nonoverlapping (dst,512) (c,1024)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) mlkem_polyvec_basemul_acc_montgomery_cached_k4_mc /\
           read PC s = word (pc + 12) /\
           C_ARGUMENTS [dst; a; b; c] s /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2 * i)))) s = x0 i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add b (word(2 * i)))) s = y0 i) /\
           (!i. i < 128 ==> read(memory :> bytes16(word_add c (word(2 * i)))) s = y0t i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(512 + 2 * i)))) s = x1 i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add b (word(512 + 2 * i)))) s = y1 i) /\
           (!i. i < 128 ==> read(memory :> bytes16(word_add c (word(256 + 2 * i)))) s = y1t i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(1024 + 2 * i)))) s = x2 i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add b (word(1024 + 2 * i)))) s = y2 i) /\
           (!i. i < 128 ==> read(memory :> bytes16(word_add c (word(512 + 2 * i)))) s = y2t i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(1536 + 2 * i)))) s = x3 i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add b (word(1536 + 2 * i)))) s = y3 i) /\
           (!i. i < 128 ==> read(memory :> bytes16(word_add c (word(768 + 2 * i)))) s = y3t i))
      (\s. read PC s = word (pc + 312) /\
           ((!i. i < 256 ==> abs(ival(x0 i)) <= &2 pow 12 /\ abs(ival(x1 i)) <= &2 pow 12 /\ abs(ival(x2 i)) <= &2 pow 12 /\ abs(ival(x3 i)) <= &2 pow 12)
            ==> (!i. i < 128 ==>
                  (ival(read(memory :> bytes16(word_add dst (word(4 * i)))) s) ==
                   basemul4_even (ival o x0) (ival o y0) (ival o y0t) (ival o x1) (ival o y1) (ival o y1t) (ival o x2) (ival o y2) (ival o y2t) (ival o x3) (ival o y3) (ival o y3t) i) (mod &3329) /\
                  (ival(read(memory :> bytes16(word_add dst (word(4 * i + 2)))) s) ==
                   basemul4_odd (ival o x0) (ival o y0) (ival o x1) (ival o y1) (ival o x2) (ival o y2) (ival o x3) (ival o y3) i) (mod &3329))))
      (MAYCHANGE [PC; S0; S1; T0; T1; T2; T3; T4; T5; T6; A0; A1; A2; A3; A4; A5; A6; A7] ,,
       MAYCHANGE [memory :> bytes(dst,512)] ,,
       MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`dst:int32`; `a:int32`; `b:int32`; `c:int32`; `x0:num->int16`; `y0:num->int16`; `y0t:num->int16`; `x1:num->int16`; `y1:num->int16`; `y1t:num->int16`; `x2:num->int16`; `y2:num->int16`; `y2t:num->int16`; `x3:num->int16`; `y3:num->int16`; `y3t:num->int16`; `pc:num`]
    MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_CORE_EXACT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  X_GEN_TAC `s:riscvstate` THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "out")) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "out" (fun th -> REWRITE_TAC[MP (SPEC `i:num` th) (ASSUME `i < 128`)]) THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `2 * i + 1` th) THEN MP_TAC(SPEC `2 * i` th)) THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 128 ==> 2 * i < 256 /\ 2 * i + 1 < 256`] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[mlkem_rv32_basemul_k4_even; mlkem_rv32_basemul_k4_odd;
              basemul4_even; basemul4_odd; pmul_acc4; pmull_acc4; pmull; o_THM] THEN
  MATCH_MP_TAC BARRETT169_BASEMUL THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC(INT_ARITH
      `abs(p0:int) <= &134217728 /\ abs(p1:int) <= &134217728 /\ abs(p2:int) <= &134217728 /\ abs(p3:int) <= &134217728 /\ abs(p4:int) <= &134217728 /\ abs(p5:int) <= &134217728 /\ abs(p6:int) <= &134217728 /\ abs(p7:int) <= &134217728
       ==> abs(p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7) <= &1073741824`) THEN
     REPEAT CONJ_TAC THEN MATCH_MP_TAC PROD_BOUND THEN ASM_REWRITE_TAC[];
     INT_ARITH_TAC]));;

(* NOTE: This must be kept in sync with the CBMC specification
 * in mlkem/src/native/rv32im/src/arith_native_rv32im.h *)

let MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_SUBROUTINE_CORRECT = prove
 (`!dst a b c:int32. !x0 y0 y0t x1 y1 y1t x2 y2 y2t x3 y3 y3t:num->int16. !pc:num.
    !stackpointer returnaddress:int32.
    aligned 2 dst /\ aligned 2 a /\ aligned 2 b /\ aligned 2 c /\
    aligned 16 stackpointer /\
    aligned 4 returnaddress /\
    ALLPAIRS nonoverlapping
      [(dst,512); (word_sub stackpointer (word 16),16)]
      [((word pc):int32,LENGTH mlkem_polyvec_basemul_acc_montgomery_cached_k4_mc);
       (a,2048); (b,2048); (c,1024)] /\
    nonoverlapping (dst,512) (word_sub stackpointer (word 16),16)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) mlkem_polyvec_basemul_acc_montgomery_cached_k4_mc /\
           read PC s = word pc /\
           read SP s = stackpointer /\
           read RA s = returnaddress /\
           C_ARGUMENTS [dst; a; b; c] s /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2 * i)))) s = x0 i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add b (word(2 * i)))) s = y0 i) /\
           (!i. i < 128 ==> read(memory :> bytes16(word_add c (word(2 * i)))) s = y0t i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(512 + 2 * i)))) s = x1 i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add b (word(512 + 2 * i)))) s = y1 i) /\
           (!i. i < 128 ==> read(memory :> bytes16(word_add c (word(256 + 2 * i)))) s = y1t i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(1024 + 2 * i)))) s = x2 i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add b (word(1024 + 2 * i)))) s = y2 i) /\
           (!i. i < 128 ==> read(memory :> bytes16(word_add c (word(512 + 2 * i)))) s = y2t i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(1536 + 2 * i)))) s = x3 i) /\
           (!i. i < 256 ==> read(memory :> bytes16(word_add b (word(1536 + 2 * i)))) s = y3 i) /\
           (!i. i < 128 ==> read(memory :> bytes16(word_add c (word(768 + 2 * i)))) s = y3t i))
      (\s. read PC s = returnaddress /\
           read SP s = stackpointer /\
           ((!i. i < 256 ==> abs(ival(x0 i)) <= &2 pow 12 /\ abs(ival(x1 i)) <= &2 pow 12 /\ abs(ival(x2 i)) <= &2 pow 12 /\ abs(ival(x3 i)) <= &2 pow 12)
            ==> (!i. i < 128 ==>
                  (ival(read(memory :> bytes16(word_add dst (word(4 * i)))) s) ==
                   basemul4_even (ival o x0) (ival o y0) (ival o y0t) (ival o x1) (ival o y1) (ival o y1t) (ival o x2) (ival o y2) (ival o y2t) (ival o x3) (ival o y3) (ival o y3t) i) (mod &3329) /\
                  (ival(read(memory :> bytes16(word_add dst (word(4 * i + 2)))) s) ==
                   basemul4_odd (ival o x0) (ival o y0) (ival o x1) (ival o y1) (ival o x2) (ival o y2) (ival o x3) (ival o y3) i) (mod &3329))))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE
        [memory :> bytes(dst,512);
         memory :> bytes(word_sub stackpointer (word 16),16)])`,
  REWRITE_TAC[fst MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_EXEC] THEN
  RISCV_ADD_RETURN_STACK_TAC MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_EXEC
    (REWRITE_RULE[fst MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_EXEC] MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_CORE_CORRECT)
    `[S0; S1]` 16);;


(* ------------------------------------------------------------------------- *)
(* Constant-time and memory-safety proof.                                    *)
(*                                                                           *)
(* We assume that RV32 MUL and MULH have operand-independent latency. The    *)
(* model therefore emits no microarchitectural timing event for them.        *)
(* ------------------------------------------------------------------------- *)

needs "s2n_bignum/riscv/proofs/consttime.ml";;
needs "mlkem_native/riscv32/proofs/consttime_aux.ml";;

let mlkem_polyvec_basemul_acc_montgomery_cached_k4_rv32im_signature =
  ([("dst","int16_t[static 256]","false");
    ("a","int16_t[static 1024]","true");
    ("b","int16_t[static 1024]","true");
    ("c","int16_t[static 512]","true")],
   "void",
   [("a","1024",2); ("b","1024",2); ("c","512",2)],
   [("dst","256",2)],
   []);;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    mlkem_polyvec_basemul_acc_montgomery_cached_k4_rv32im_signature
    MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_SUBROUTINE_CORRECT
    MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_EXEC;;

let MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_SUBROUTINE_SAFE = time prove
 (`exists f_events.
     forall e dst a b c pc stackpointer returnaddress.
       aligned 2 dst /\
       aligned 2 a /\
       aligned 2 b /\
       aligned 2 c /\
       aligned 16 stackpointer /\
       aligned 4 returnaddress /\
       ALLPAIRS nonoverlapping
         [dst,512; word_sub stackpointer (word 16),16]
         [word pc,LENGTH mlkem_polyvec_basemul_acc_montgomery_cached_k4_mc; a,2048; b,2048; c,1024] /\
       nonoverlapping (dst,512) (word_sub stackpointer (word 16),16)
       ==> ensures riscv
           (\s. aligned_bytes_loaded s (word pc) mlkem_polyvec_basemul_acc_montgomery_cached_k4_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read RA s = returnaddress /\
                C_ARGUMENTS [dst; a; b; c] s /\
                read events s = e)
           (\s. read PC s = returnaddress /\
                exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events a b c dst pc
                         (word_sub stackpointer (word 16)) returnaddress /\
                  memaccess_inbounds e2
                    [a,2048; b,2048; c,1024; dst,512;
                     word_sub stackpointer (word 16),16]
                    [dst,512; word_sub stackpointer (word 16),16])
           (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars MLKEM_POLYVEC_BASEMUL_ACC_MONTGOMERY_CACHED_K4_EXEC);;
