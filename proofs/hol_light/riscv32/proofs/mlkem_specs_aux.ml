(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Plantard multiplication by constants for the RV32IM ML-KEM proofs.       *)
(* ========================================================================= *)

(* The RV32IM kernels multiply by constants modulo q = 3329 with the signed
   Plantard multiplication of Huang et al. (l = 16, alpha = 3). For a
   multiplier m, the constant is c = b * q^-1 mod^+- 2^32 with
   b = m * (-2^32) mod^+- q, and the instructions compute

     plantard c a = mulh(((a * c) mod^+- 2^32 >> 16) + 8, q * 2^16).

   `CONGBOUND_PLANTARD` proves that, for |a| <= 2^19, the result is
   congruent to a * m modulo q and lies in [-1664, 1664].

   The base multiplication instead scales its 32-bit sums of products by
   169 = 2^-16 mod q with a Barrett multiplication, `barrett169`.
   `BARRETT169_CONG` proves the congruence and the output range for inputs of
   magnitude at most 2^30. *)

needs "s2n_bignum/riscv/proofs/base.ml";;
needs "mlkem_native/common/mlkem_specs.ml";;

let plantard = define
 `plantard (c:int32) (a:int32):int32 =
    riscv_mulh (word_add (word_ishr (word_mul a c) 16) (word 8))
               (word 218169344)`;;

let IVAL_WORD_MUL_SX32_64_EXACT = prove
 (`!x:int32. !y:int32.
    ival(word_mul (word_sx x:int64) (word_sx y:int64)) =
    ival x * ival y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_mul a b:int64 = iword(ival a * ival b)`] THEN
  SIMP_TAC[IVAL_WORD_SX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:int32` IVAL_BOUND) THEN
  MP_TAC(ISPEC `y:int32` IVAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN STRIP_TAC THEN
  BOUNDER_TAC[]);;

let IVAL_WORD_SUBWORD_DIV_32 = prove
 (`!x:int64. ival(word_subword x (32,32):int32) = ival x div &2 pow 32`,
  REWRITE_TAC[GSYM DIMINDEX_16; GSYM IVAL_WORD_ISHR] THEN
  GEN_TAC THEN REWRITE_TAC[DIMINDEX_16] THEN BITBLAST_TAC);;

let IVAL_RISCV_MULH = prove
 (`!x y:int32. ival(riscv_mulh x y) = (ival x * ival y) div &2 pow 32`,
  REWRITE_TAC[riscv_mulh; IVAL_WORD_SUBWORD_DIV_32;
              IVAL_WORD_MUL_SX32_64_EXACT]);;

let PLANTARD_INT_CORE = prove
 (`!t p:int.
     -- &2147483648 <= t /\ t < &2147483648 /\
     (t * &3329 == p) (mod &4294967296) /\
     -- &872415232 <= p /\ p <= &872415232
     ==> &4294967296 * (((t div &65536 + &8) * &218169344) div &4294967296) =
         t * &3329 - p /\
         -- &1664 <= ((t div &65536 + &8) * &218169344) div &4294967296 /\
         ((t div &65536 + &8) * &218169344) div &4294967296 <= &1664`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `k:int`) STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`t:int`; `&65536:int`] INT_DIVISION) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  ABBREV_TAC `h = t div &65536` THEN ABBREV_TAC `l = t rem &65536` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `((h + &8) * &218169344) div &4294967296 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_DIV_UNIQ THEN
    EXISTS_TAC `p + &3329 * (&524288 - l):int` THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC]);;

let IVAL_WORD_MUL_CONG32 = prove
 (`!a c:int32. (ival(word_mul a c) == ival a * ival c) (mod &4294967296)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_RULE `word_mul a b:int32 = iword(ival a * ival b)`] THEN
  MP_TAC(ISPEC `ival(a:int32) * ival(c:int32)`
    (INST_TYPE [`:32`,`:N`] IVAL_IWORD_CONG)) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN
  REWRITE_TAC[]);;

let IVAL_PLANTARD = prove
 (`!a c:int32.
     ival(plantard c a) =
     ((ival(word_mul a c) div &65536 + &8) * &218169344) div &4294967296`,
  REPEAT GEN_TAC THEN REWRITE_TAC[plantard; IVAL_RISCV_MULH] THEN
  SUBGOAL_THEN
   `ival(word_add (word_ishr (word_mul (a:int32) c) 16) (word 8):int32) =
    ival(word_mul a c) div &65536 + &8`
  SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
      `word_add x (word 8):int32 = iword(ival x + &8)`; IVAL_WORD_ISHR] THEN
    CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN
    MATCH_MP_TAC IVAL_IWORD THEN
    REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN
    MP_TAC(ISPEC `word_mul (a:int32) c` IVAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN
    MP_TAC(SPECL [`ival(word_mul (a:int32) c)`; `&65536:int`] INT_DIVISION) THEN
    CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV));;

let PLANTARD_WORD = prove
 (`!a c:int32. !b:int.
     abs(ival a) <= &524288 /\
     (ival c * &3329 == b) (mod &4294967296) /\
     abs b <= &1664
     ==> &4294967296 * ival(plantard c a) =
         ival(word_mul a c) * &3329 - ival a * b /\
         -- &1664 <= ival(plantard c a) /\ ival(plantard c a) <= &1664`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IVAL_PLANTARD] THEN
  MATCH_MP_TAC PLANTARD_INT_CORE THEN
  MP_TAC(ISPEC `word_mul (a:int32) c` IVAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`a:int32`; `c:int32`] IVAL_WORD_MUL_CONG32) THEN
    UNDISCH_TAC `(ival(c:int32) * &3329 == b) (mod &4294967296)` THEN
    MATCH_ACCEPT_TAC(INTEGER_RULE
     `!x a c q b n:int.
        (c * q == b) (mod n) ==> (x == a * c) (mod n) ==> (x * q == a * b) (mod n)`);
    MP_TAC(SPECL [`abs(ival(a:int32))`; `&524288:int`; `abs(b:int)`;
                  `&1664:int`] INT_LE_MUL2) THEN
    ASM_REWRITE_TAC[INT_ABS_POS; GSYM INT_ABS_MUL] THEN INT_ARITH_TAC]);;

let PLANTARD_CONG_LEMMA = prove
 (`!r t x a' k b n m p:int.
      (n * m == &1) (mod p) /\ (n * k + b == &0) (mod p) /\
      (x == a') (mod p) /\ n * r = t * p - x * b
      ==> (r == a' * k) (mod p)`,
  INTEGER_TAC);;

let CONGBOUND_PLANTARD = prove
 (`!a a' l u c b k.
     ((ival a == a') (mod &3329) /\ l <= ival a /\ ival a <= u)
     ==> -- &524288 <= l /\ u <= &524288 /\
         (ival c * &3329 == b) (mod &4294967296) /\
         -- &1664 <= b /\ b <= &1664 /\
         (&4294967296 * k + b == &0) (mod &3329)
         ==> (ival(plantard c a) == a' * k) (mod &3329) /\
             -- &1664 <= ival(plantard c a) /\ ival(plantard c a) <= &1664`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int32`; `c:int32`; `b:int`] PLANTARD_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PLANTARD_CONG_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`ival(word_mul (a:int32) c)`; `ival(a:int32)`; `b:int`;
    `&4294967296:int`; `&1929:int`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV);;

let CADD_Q_LEMMA = prove
 (`!r:int32. -- &1664 <= ival r /\ ival r <= &1664
     ==> ival(word_zx (word_add r (word_and (word_ishr r 31) (word 3329))):int16) =
         if ival r < &0 then ival r + &3329 else ival r`,
  BITBLAST_TAC);;

let IVAL_WORD_SX_16_32 = prove
 (`!x:int16. ival(word_sx x:int32) = ival x`,
  SIMP_TAC[IVAL_WORD_SX; DIMINDEX_16; DIMINDEX_32; ARITH]);;

let PLANTARD_INT16_INPUT = prove
 (`!x:int16. abs(ival(word_sx x:int32)) <= &524288`,
  GEN_TAC THEN REWRITE_TAC[IVAL_WORD_SX_16_32] THEN
  MP_TAC(ISPEC `x:int16` IVAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN INT_ARITH_TAC);;

let PLANTARD_CONST = prove
 (`!a c:int32. !b k:int.
     abs(ival a) <= &524288 /\
     (ival c * &3329 == b) (mod &4294967296) /\
     abs b <= &1664 /\
     (&4294967296 * k + b == &0) (mod &3329)
     ==> (ival(plantard c a) == ival a * k) (mod &3329) /\
         abs(ival(plantard c a)) <= &1664`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int32`; `ival(a:int32)`; `ival(a:int32)`; `ival(a:int32)`;
                `c:int32`; `b:int`; `k:int`] CONGBOUND_PLANTARD) THEN
  REWRITE_TAC[INT_LE_REFL; INTEGER_RULE `(x:int == x) (mod n)`] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let IVAL_WORD_ZX_32_16_SMALL = prove
 (`!r:int32. abs(ival r) <= &1664 ==> ival(word_zx r:int16) = ival r`,
  REWRITE_TAC[INT_ABS_BOUNDS] THEN BITBLAST_TAC);;

(* ------------------------------------------------------------------------- *)
(* Barrett multiplication by 2^-16 mod q for the base multiplication.        *)
(* ------------------------------------------------------------------------- *)

let barrett169 = define
 `barrett169 (t:int32):int32 =
    word_sub (word_mul t (word 169))
             (word_mul (riscv_mulh t (word 218038292)) (word 3329))`;;

let BARRETT169_INT = prove
 (`!t:int. abs t <= &1073741824
     ==> -- &417 <= t * &169 - ((t * &218038292) div &4294967296) * &3329 /\
         t * &169 - ((t * &218038292) div &4294967296) * &3329 <= &3745`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t * &218038292:int`; `&4294967296:int`] INT_DIVISION) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  ABBREV_TAC `qq = (t * &218038292) div &4294967296` THEN
  ABBREV_TAC `rr = (t * &218038292) rem &4294967296` THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(t * &1044:int) <= &1121009813504` MP_TAC THENL
   [REWRITE_TAC[INT_ABS_MUL] THEN CONV_TAC INT_REDUCE_CONV THEN
    ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_INT_ARITH_TAC);;

let IVAL_BARRETT169 = prove
 (`!t:int32. abs(ival t) <= &1073741824
     ==> ival(barrett169 t) =
         ival t * &169 - ((ival t * &218038292) div &4294967296) * &3329`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[barrett169] THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_mul t (word 169)) (word_mul m (word 3329)):int32 =
    iword(ival t * &169 - ival m * &3329)`] THEN
  REWRITE_TAC[IVAL_RISCV_MULH] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_32] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN
  MP_TAC(SPEC `ival(t:int32)` BARRETT169_INT) THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

let BARRETT169_CONG = prove
 (`!t:int32. abs(ival t) <= &1073741824
     ==> (ival(barrett169 t) == &(inverse_mod 3329 65536) * ival t) (mod &3329) /\
         -- &417 <= ival(barrett169 t) /\ ival(barrett169 t) <= &3745`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IVAL_BARRETT169; BARRETT169_INT] THEN
  CONV_TAC(ONCE_DEPTH_CONV INVERSE_MOD_CONV) THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_REM_EQ; int_congruent] THEN
  EXISTS_TAC `--((ival(t:int32) * &218038292) div &4294967296)` THEN
  INT_ARITH_TAC);;

let IVAL_WORD_ZX_32_16_BARRETT = prove
 (`!r:int32. -- &417 <= ival r /\ ival r <= &3745 ==> ival(word_zx r:int16) = ival r`,
  BITBLAST_TAC);;

let PROD_BOUND = prove
 (`!x:int16 y:int16. abs(ival x) <= &2 pow 12 ==> abs(ival x * ival y) <= &134217728`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ABS_MUL] THEN
  MP_TAC(ISPEC `y:int16` IVAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(ival(y:int16)) <= &32768` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC INT_LE_TRANS `&4096 * &32768:int` THEN CONJ_TAC THENL
   [MATCH_MP_TAC INT_LE_MUL2 THEN REWRITE_TAC[INT_ABS_POS] THEN
    ASM_INT_ARITH_TAC;
    INT_ARITH_TAC]);;

let BARRETT169_BASEMUL = prove
 (`!t t':int. abs t <= &1073741824 /\ t' = t
     ==> (ival(word_zx(barrett169(iword t:int32)):int16) ==
          (&(inverse_mod 3329 65536) * t') rem &3329) (mod &3329)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  SUBGOAL_THEN `ival(iword t:int32) = t` ASSUME_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `iword t:int32` BARRETT169_CONG) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[IVAL_WORD_ZX_32_16_BARRETT] THEN
  MATCH_MP_TAC INT_CONG_TRANS THEN
  EXISTS_TAC `&(inverse_mod 3329 65536) * t:int` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_CONG_RREM] THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Congruence and bound propagation for the NTT and inverse NTT proofs.      *)
(* ------------------------------------------------------------------------- *)

(* The NTT proofs simulate the complete routine. Every Plantard product is
   folded into `plantard c a` as soon as it is computed and abbreviated by a
   fresh variable. At the end, `RV32_LOCAL_CONGBOUND_RULE` derives a
   congruence and a bound for each abbreviation in order, and
   `ASM_CONGBOUND_RULE` combines them for each output coefficient. Stores
   and reloads of coefficients appear as `word_sx(word_zx t)`;
   `WORD_ZX_32_16_SX` turns the truncation into a sign extension that
   `ASM_CONGBOUND_RULE` understands. *)

let WORD_ZX_32_16_SX = prove
 (`!x:int32. (word_zx x:int16) = word_sx x`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let PLANTARD_EXPANDED = prove
 (`!a c:int32. plantard c a =
     word_subword
      (word_mul (word_sx (word_add (word_ishr (word_mul a c) 16) (word 8)):int64)
                (word 218169344))
      (32,32)`,
  REWRITE_TAC[plantard; riscv_mulh] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[]);;

(* Congruence and bound for `plantard (word n) a`, given those of `a`. The
   constant b = ival(word n) * q mod^+- 2^32 and the multiplier
   k = -b * 2^-32 mod q are computed from n. *)
let PLANTARD_CONGBOUND_RULE =
  let q = num 3329 and two32 = power_num (num 2) (num 32) in
  let modpm a m =
    let r = mod_num a m in if r >=/ m // num 2 then r -/ m else r in
  let inv32 =
    let rec find k =
      if mod_num (k */ two32) q =/ num 1 then k else find (k +/ num 1) in
    find (num 1) in
  let side_conv =
    DEPTH_CONV WORD_RED_CONV THENC
    REWRITE_CONV[GSYM INT_REM_EQ] THENC INT_REDUCE_CONV in
  fun lfn tm ->
    let c = rand(rator tm) and a = rand tm in
    let th0 = WEAKEN_INTCONG_RULE q (ASM_CONGBOUND_RULE lfn a) in
    let n = dest_numeral(rand c) in
    let ic = if n >=/ power_num (num 2) (num 31) then n -/ two32 else n in
    let b = modpm (ic */ q) two32 in
    let k = mod_num (minus_num b */ inv32) q in
    let th1 = SPECL [c; mk_intconst b; mk_intconst k]
                (MATCH_MP CONGBOUND_PLANTARD th0) in
    MP th1 (EQT_ELIM(side_conv(lhand(concl th1))));;

let rec RV32_LOCAL_CONGBOUND_RULE lfn asms =
  match asms with
    [] -> lfn
  | th::ths ->
      let bod,var = dest_eq (concl th) in
      let th1 = PLANTARD_CONGBOUND_RULE lfn bod in
      let th2 = SUBS[th] th1 in
      RV32_LOCAL_CONGBOUND_RULE ((var |-> th2) lfn) ths;;

(* After a step, fold a completed Plantard product in a register into
   `plantard c a` and abbreviate it. *)
let RV32_PLANTARD_ABBREV_TAC =
  let regpat = `read (R:(riscvstate,int32)component) (s:riscvstate) = t` in
  let is_reg tm = can (term_match [] regpat) tm in
  let pam = can (term_match [] `plantard c a`) in
  let is_cand tm =
    try let f = fst(dest_const(fst(strip_comb tm))) in
        f = "word_subword" || f = "word_ishr"
    with Failure _ -> false in
  let conv =
    RAND_CONV (REWRITE_CONV[GSYM PLANTARD_EXPANDED]) in
  let ttac th (asl,w) =
    let th' = CONV_RULE conv th in
    let tms = filter (not o is_var)
                (sort free_in (find_terms pam (rand(concl th')))) in
    (MP_TAC th' THEN MAP_EVERY AUTO_ABBREV_TAC tms THEN DISCH_TAC) (asl,w) in
  TRY(FIRST_X_ASSUM(ttac o check (fun th ->
        is_reg(concl th) && is_cand(rand(concl th)))));;

(* Step until the program counter reaches `word(pc + n)`, applying `tac`
   after each instruction. *)
let RV32_STEP_UNTIL_PC_TAC exec target tac =
  let pcpat = `read PC (s:riscvstate)` in
  let is_target th =
    let c = concl th in
    is_eq c && rand c = target && can (term_match [] pcpat) (lhand c) in
  let rec go n (asl,w) =
    if exists (is_target o snd) asl then ALL_TAC (asl,w)
    else (RISCV_STEPS_TAC exec [n] THEN tac THEN go (n + 1)) (asl,w) in
  go 1;;
