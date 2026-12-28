(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The rounded division in the AVX2 compression code.                        *)
(*                                                                           *)
(* The code takes the high half h of a product (VPMULHW), and then computes  *)
(* ((h * k) DIV 2^14 + 1) DIV 2, where k is a power of 2 (VPMULHRSW).        *)
(* ========================================================================= *)

needs "mlkem_native/common/rounded_division.ml";;

(* ------------------------------------------------------------------------- *)
(* The word operations in natural numbers.                                   *)
(* ------------------------------------------------------------------------- *)

let VAL_WORD_OPERATIONS =
  let mask k = GEN `w:N word` (CONV_RULE NUM_REDUCE_CONV
    (ISPECL [`w:N word`; mk_small_numeral k] VAL_WORD_AND_MASK_WORD)) in
  end_itlist CONJ
   [VAL_WORD_SUBWORD; VAL_WORD; VAL_WORD_ADD; VAL_WORD_MUL; VAL_WORD_USHR;
    VAL_WORD_SHL; mask 4; mask 5; mask 10; mask 11];;

let HIGH_HALF_20159 = prove
 (`!w:int16. val w < 32768
             ==> word_subword (word_mul (word_sx w) (word 20159):int32)
                              (16,16):int16 =
                 word((20159 * val w) DIV 65536)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_sx(w:int16):int32 = word(val w)` SUBST1_TAC THENL
   [MATCH_MP_TAC WORD_SX_SMALL THEN WORD_SIZE_REDUCE_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_OPERATIONS] THEN
  WORD_SIZE_REDUCE_TAC THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `x < 32768 ==> x < 4294967296 /\ x * 20159 < 4294967296`] THEN
  REWRITE_TAC[MULT_SYM]);;

let WORD_SX_WORD_SMALL = prove
 (`!h. h < 32768 ==> word_sx(word h:int16):int32 = word h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `word h:int16` (INST_TYPE [`:32`,`:N`] WORD_SX_SMALL)) THEN
  REWRITE_TAC[VAL_WORD] THEN WORD_SIZE_REDUCE_TAC THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `x < 32768 ==> x < 65536`]);;

(* Two rounding steps are one: for k = 2^i with i < 14,                      *)
(* ((n DIV 2^16 * k) DIV 2^14 + 1) DIV 2 = (n + 2^(30-i)) DIV 2^(31-i)       *)

let ROUND_HALF_RULE =
  let DIV_ADD_DIV = prove
   (`!n a b c. ~(a = 0)
               ==> (n DIV a + c) DIV b = (n + c * a) DIV (a * b)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM DIV_DIV] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[DIV_MULT_ADD]) in
  fun k ->
    let j = 16384 / k in
    let combine n a b c = CONV_RULE NUM_REDUCE_CONV
     (SPECL [n; mk_small_numeral a; mk_small_numeral b; mk_small_numeral c]
            DIV_ADD_DIV) in
    let th = ARITH_RULE
     (vsubst [mk_small_numeral k,`k:num`; mk_small_numeral j,`j:num`]
        `(n DIV 65536 * k) DIV 16384 = n DIV 65536 DIV j`) in
    GEN_ALL(TRANS (AP_THM (AP_TERM `(DIV)`
                     (AP_THM (AP_TERM `(+)` th) `1`)) `2`)
             (TRANS (combine `n DIV 65536` j 2 1)
                    (combine `n:num` 65536 (2 * j) j)));;

(* ------------------------------------------------------------------------- *)
(* Solve goals compress_avx2 x = compress_d x in which the first step of the *)
(* code is already the word h = word(n DIV 2^16). `k` is the last factor,    *)
(* `quotient` the result of the code as a single rounded division, and       *)
(* `bound` its maximum.                                                      *)
(* ------------------------------------------------------------------------- *)

let COMPRESS_MULHRS_TAC k quotient bound =
  let small = ARITH_RULE(vsubst [mk_small_numeral k,`k:num`]
   `h < 8192
    ==> h < 4294967296 /\ h * k < 4294967296 /\
        (h * k) DIV 16384 < 4294967296 /\
        (h * k) DIV 16384 + 1 < 4294967296 /\
        ((h * k) DIV 16384 + 1) DIV 2 < 65536`)
  and divided_by d t = is_binop `(DIV)` t && rand t = d in
  W(fun (_,w) ->
    let h = find_term (divided_by `65536`) w in
    SUBGOAL_THEN (mk_binop `(<):num->num->bool` h `8192`) ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[WORD_SX_WORD_SMALL; ARITH_RULE `h < 8192 ==> h < 32768`] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_OPERATIONS] THEN
  WORD_SIZE_REDUCE_TAC THEN ASM_SIMP_TAC[MOD_LT; small] THEN
  REWRITE_TAC[ROUND_HALF_RULE k] THEN
  W(fun (_,w) ->
    let q = find_term (divided_by (rand quotient)) w in
    SUBGOAL_THEN (mk_eq(lhand q,lhand quotient)) SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC]) THEN
  COMPRESS_QUOTIENT_TAC quotient bound THEN
  REWRITE_TAC[DIV_1; MOD_MOD_REFL];;

(* ------------------------------------------------------------------------- *)
(* For d = 10 and 11, the code first multiplies x by 8 * 20159 = 161272. It  *)
(* takes the high half, and subtracts 1 if the low half is less than x + c.  *)
(* The result is (161271 * x - c) DIV 2^16.                                  *)
(* ------------------------------------------------------------------------- *)

let WORD_BORROW = prove
 (`!l m:int16.
        val m < 32768
        ==> word_ushr (word_and (word_not l) (word_sub l m)) 15 =
            word(bitval(val l < val m))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_USHR; VAL_WORD_BITVAL] THEN
  MP_TAC(ISPEC `word_and (word_not l) (word_sub l m):int16` MSB_VAL) THEN
  MP_TAC(ISPEC `l:int16` MSB_VAL) THEN
  MP_TAC(ISPEC `word_sub l m:int16` MSB_VAL) THEN
  SIMP_TAC[BIT_WORD_AND; BIT_WORD_NOT] THEN WORD_SIZE_REDUCE_TAC THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`l:int16`; `m:int16`] VAL_WORD_SUB_CASES) THEN
  MP_TAC(ISPEC `l:int16` VAL_BOUND) THEN
  MP_TAC(ISPEC `word_and (word_not l) (word_sub l m):int16` VAL_BOUND) THEN
  WORD_SIZE_REDUCE_TAC THEN
  POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `val(m:int16) < 32768` THEN
  SPEC_TAC(`val(word_and (word_not l) (word_sub l m):int16)`,`a:num`) THEN
  SPEC_TAC(`val(word_sub l m:int16)`,`d:num`) THEN
  SPEC_TAC(`val(l:int16)`,`l:num`) THEN SPEC_TAC(`val(m:int16)`,`m:num`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES]) THEN
  ASM_CASES_TAC `32768 <= a` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HIGH_HALF_MINUS_BORROW = prove
 (`!x:int16 c.
     1 <= val x /\ val x < 3329 /\ c < 40
     ==> word_sub
          (word_subword
            (word_mul (word_sx (word_shl x 3)) (word 20159):int32)
            (16,16):int16)
          (word_ushr (word_and (word_not (word_mul x (word 30200)))
                               (word_sub (word_mul x (word 30200))
                                         (word_add x (word c)))) 15) =
         word((161271 * val x - c) DIV 65536)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_shl x 3:int16) = 8 * val x` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_OPERATIONS] THEN WORD_SIZE_REDUCE_TAC THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[HIGH_HALF_20159;
               ARITH_RULE `x < 3329 ==> 8 * x < 32768`] THEN
  SUBGOAL_THEN `val(word_add x (word c):int16) = val x + c` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_OPERATIONS] THEN WORD_SIZE_REDUCE_TAC THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `c < 40 ==> c < 65536`] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[WORD_BORROW;
               ARITH_RULE `x < 3329 /\ c < 40 ==> x + c < 32768`] THEN
  REWRITE_TAC[VAL_WORD_OPERATIONS] THEN WORD_SIZE_REDUCE_TAC THEN
  SUBGOAL_THEN
   `(val(x:int16) * 30200) MOD 65536 = (161272 * val x) MOD 65536`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `161272 * x = (2 * x) * 65536 + x * 30200`;
                MOD_MULT_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `20159 * 8 * x = 161272 * x`] THEN
  MP_TAC(SPECL [`161272 * val(x:int16)`; `65536`] DIVISION) THEN
  WORD_SIZE_REDUCE_TAC THEN
  SPEC_TAC(`(161272 * val(x:int16)) DIV 65536`,`h:num`) THEN
  SPEC_TAC(`(161272 * val(x:int16)) MOD 65536`,`l:num`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(161271 * val(x:int16) - c) DIV 65536 = h - bitval(l < val x + c)`
  SUBST1_TAC THENL
   [ASM_CASES_TAC `l < val(x:int16) + c` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES; SUB_0] THEN
    MATCH_MP_TAC DIV_UNIQ THENL
     [EXISTS_TAC `(l + 65536) - (val(x:int16) + c)`;
      EXISTS_TAC `l - (val(x:int16) + c)`] THEN
    ASM_ARITH_TAC;
    SUBGOAL_THEN `bitval(l < val(x:int16) + c) <= h`
     (fun th -> REWRITE_TAC[WORD_SUB; th]) THEN
    ASM_CASES_TAC `l < val(x:int16) + c` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN ASM_ARITH_TAC]);;
