(*
 * Copyright (c) The mlkem-native project authors
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Congruences for layered transforms (NTTs), proved layer by layer.         *)
(*                                                                           *)
(* An output of an NTT is a sum of n = 2^L terms f(i) * r^i modulo p. The    *)
(* code computes it with L layers of butterflies. Expanding every output to  *)
(* its n terms ignores the layers and takes n^2 coefficients. Here each      *)
(* butterfly is matched with one instance of the recursion                   *)
(*                                                                           *)
(*   sum_{i < 2m} f(t + s i) r^i =      sum_{i < m} f(t + 2s i) (r^2)^i      *)
(*                                 + r * sum_{i < m} f(t + s + 2s i) (r^2)^i *)
(*                                                                           *)
(* and all outputs share the results for the inner layers: n * L butterflies *)
(* in total. Size, root and modulus are parameters, and the order of inputs  *)
(* and outputs does not matter, since it only affects f and r.               *)
(* ========================================================================= *)

needs "Library/words.ml";;
needs "Library/isum.ml";;
needs "mlkem_native/common/mlkem_specs.ml";;

(* ------------------------------------------------------------------------- *)
(* Sums over every s-th value of f, starting at f(t), and their recursion.   *)
(* ------------------------------------------------------------------------- *)

let strided_sum = new_definition
 `strided_sum (f:num->int) m s t r =
    isum {i | i < m} (\i. f(t + s * i) * r pow i)`;;

let STRIDED_SUM_CLAUSES = prove
 (`strided_sum f 0 s t r = &0 /\
   strided_sum f (SUC m) s t r =
   strided_sum f m s t r + f(t + s * m) * r pow m`,
  SIMP_TAC[strided_sum; NUMSEG_CLAUSES_LT; ISUM_CLAUSES; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[IN_ELIM_THM; LT_REFL] THEN MATCH_ACCEPT_TAC INT_ADD_SYM);;

let STRIDED_SUM_1 = prove
 (`strided_sum f 1 s t r = f t`,
  REWRITE_TAC[num_CONV `1`; STRIDED_SUM_CLAUSES] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; INT_POW] THEN INT_ARITH_TAC);;

let STRIDED_SUM_DOUBLE = prove
 (`!m. strided_sum f (2 * m) s t r =
       strided_sum f m (2 * s) t (r * r) +
       r * strided_sum f m (2 * s) (t + s) (r * r)`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[STRIDED_SUM_CLAUSES; MULT_CLAUSES; ADD_CLAUSES;
                  ARITH_RULE `2 + n = SUC(SUC n)`] THEN
  REWRITE_TAC[INT_ADD_LID; INT_MUL_RZERO; INT_ADD_LDISTRIB] THEN
  REWRITE_TAC[ARITH_RULE `(t + s) + (2 * s) * m = t + s + s * 2 * m`;
              ARITH_RULE `(2 * s) * m = s * 2 * m`;
              INT_POW; INT_POW_MUL; GSYM INT_POW_POW; INT_POW_2] THEN
  INT_ARITH_TAC);;

let STRIDED_SUM_CONG = prove
 (`!m. (r == q) (mod p)
       ==> (strided_sum f m s t r == strided_sum f m s t q) (mod p)`,
  GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[STRIDED_SUM_CLAUSES; INTEGER_RULE `(x:int == x) (mod p)`] THEN
  MATCH_MP_TAC INT_CONG_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_CONG_MUL THEN
  ASM_SIMP_TAC[INT_CONG_POW; INTEGER_RULE `(x:int == x) (mod p)`]);;

(* The two shapes in the specifications of forward and inverse transforms *)

let ISUM_STRIDED_SUM = prove
 (`isum (0..n) (\i. f(s * i + t) * r pow i) =
   strided_sum f (n + 1) s t r`,
  REWRITE_TAC[strided_sum] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ADD_SYM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_ELIM_THM] THEN ARITH_TAC);;

let ISUM_STRIDED_SUM_1 = prove
 (`isum (0..n) (\i. f i * r pow i) = strided_sum f (n + 1) 1 0 r`,
  REWRITE_TAC[GSYM ISUM_STRIDED_SUM; MULT_CLAUSES; ADD_CLAUSES]);;

let ISUM_INVERSE_STRIDED_SUM = prove
 (`c * isum (0..n) (\i. f i * g pow ((2 * i + 1) * k)) =
   (c * g pow k) * strided_sum f (n + 1) 1 0 (g pow (2 * k))`,
  REWRITE_TAC[GSYM ISUM_STRIDED_SUM_1; GSYM INT_MUL_ASSOC;
              GSYM ISUM_LMUL] THEN
  AP_TERM_TAC THEN ABS_TAC THEN REWRITE_TAC[INT_POW_POW] THEN
  REWRITE_TAC[ARITH_RULE `(2 * i + 1) * k = k + (2 * k) * i`; INT_POW_ADD] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Congruences for single steps of the code.                                 *)
(*                                                                           *)
(* `rule` is a congruence-and-bound rule such as ASM_CONGBOUND_RULE: given   *)
(* known facts about some words, it returns                                  *)
(*                                                                           *)
(*   |- (ival w == e) (mod q) /\ l <= ival w /\ ival w <= u                  *)
(*                                                                           *)
(* with e in terms of those words. Here it only sees one operation at a      *)
(* time: the known facts say (ival v == ival v) for each operand v. So e is  *)
(* just the last step, such as `ival x + ival y` for `word_add x y`.         *)
(*                                                                           *)
(* `known` are the initial facts, and `defs` the theorems |- w = v that      *)
(* abbreviate a word w of the code by a variable v, in the order of the      *)
(* code. The result is a function from words to the theorem above, with      *)
(* modulus p. It proves each theorem only once.                              *)
(* ------------------------------------------------------------------------- *)

let CONGBOUND_STEP_RULE =
  let atom_rule = MATCH_MP(prove
   (`(x:int == e) (mod p) /\ b ==> (x == x) (mod p) /\ b`,
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INTEGER_TAC))
  and rename_rule = MATCH_MP(prove
   (`(w:N word) = v
     ==> (ival w == e) (mod p) /\ l <= ival w /\ ival w <= u
         ==> (ival v == e) (mod p) /\ l <= ival v /\ ival v <= u`,
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[])) in
  fun rule p known defs ->
    let known = ref known and steps = ref undefined in
    let remember w th =
      steps := (w |-> th) (!steps);
      known := (w |-> atom_rule th) (!known) in
    let rec step w =
      try apply (!steps) w with Failure _ ->
      let operands = filter (can dest_word_ty o type_of) (snd(strip_comb w)) in
      do_list (ignore o step) operands;
      let th = WEAKEN_INTCONG_RULE p (rule (!known) w) in
      remember w th; th in
    do_list (fun def -> let w,v = dest_eq(concl def) in
                        remember v (MATCH_MP (rename_rule def) (step w))) defs;
    step;;

(* ------------------------------------------------------------------------- *)
(* Closed congruences modulo p. Each one is proved only once, since the      *)
(* butterflies of a block all use the same constants.                        *)
(* ------------------------------------------------------------------------- *)

let CLOSED_CONG_RULE =
  let conv = GEN_REWRITE_CONV I [GSYM INT_REM_EQ] THENC
             ONCE_DEPTH_CONV INVERSE_MOD_CONV THENC
             DIMINDEX_INT_REDUCE_CONV
  and proved = ref undefined in
  fun tm ->
    try apply (!proved) tm with Failure _ ->
    let th = EQT_ELIM(conv tm) in
    proved := (tm |-> th) (!proved); th;;

(* ------------------------------------------------------------------------- *)
(* The layers. LAYERED_SUM_RULE p step leaf f returns a function that maps   *)
(* a word w, a constant k and m, s, t, r to the theorem                      *)
(*                                                                           *)
(*   |- (ival w == k * strided_sum f m s t r) (mod p)                        *)
(*                                                                           *)
(* where m is a power of 2. `step` comes from CONGBOUND_STEP_RULE, and       *)
(* `leaf` proves |- f t = ival x for each input x of the transform. The rule *)
(* follows the code from w down to the inputs: a sum or difference is a      *)
(* butterfly and halves m; a multiplication by a constant changes k; and a   *)
(* reduction changes nothing. It fails if the code computes something else.  *)
(* ------------------------------------------------------------------------- *)

let LAYERED_SUM_RULE =
  let double_rule = MATCH_MP(prove
   (`2 * m = m2 /\ 2 * s = s2 /\ t + s = t2 /\ (r * r == q) (mod p)
     ==> (strided_sum f m2 s t r ==
          strided_sum f m s2 t q + r * strided_sum f m s2 t2 q) (mod p)`,
    STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (is_eq o concl))) THEN
    REWRITE_TAC[STRIDED_SUM_DOUBLE] THEN
    MATCH_MP_TAC INT_CONG_ADD THEN
    ASM_SIMP_TAC[STRIDED_SUM_CONG; INT_CONG_MUL;
                 INTEGER_RULE `(x:int == x) (mod p)`]))
  and leaf_rule = MATCH_MP(prove
   (`f t = x ==> (x == &1 * strided_sum f 1 s t r) (mod p)`,
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[STRIDED_SUM_1; INT_MUL_LID] THEN INTEGER_TAC))
  and scale_rule = MATCH_MP(INTEGER_RULE
   `(c * k' == k) (mod p) /\ (x == k' * w) (mod p)
    ==> (c * x:int == k * w) (mod p)`)
  and scale_rule' = MATCH_MP(INTEGER_RULE
   `(c * k' == k) (mod p) /\ (x == k' * w) (mod p)
    ==> (x * c:int == k * w) (mod p)`)
  and add_rule = MATCH_MP(INTEGER_RULE
   `(w:int == u + r * v) (mod p) /\ (k * r == c) (mod p) /\
    (x == k * u) (mod p) /\ (y == c * v) (mod p)
    ==> (x + y:int == k * w) (mod p)`)
  and sub_rule = MATCH_MP(INTEGER_RULE
   `(w:int == u + r * v) (mod p) /\ (k * r == --c) (mod p) /\
    (x == k * u) (mod p) /\ (y == c * v) (mod p)
    ==> (x - y:int == k * w) (mod p)`)
  and trans_rule = MATCH_MP INT_CONG_TRANS
  and add_rule' = MATCH_MP(INTEGER_RULE
   `(w:int == u + r * v) (mod p) /\ (k * r == c) (mod p) /\
    (x == c * v) (mod p) /\ (y == k * u) (mod p)
    ==> (x + y:int == k * w) (mod p)`)
  and sub_rule' = MATCH_MP(INTEGER_RULE
   `(w:int == u + r * v) (mod p) /\ (k * r == c) (mod p) /\
    (k == --e) (mod p) /\ (x == c * v) (mod p) /\ (y == e * u) (mod p)
    ==> (x - y:int == k * w) (mod p)`) in
  let rec inverse a p = (* a^-1 modulo p *)
    if a =/ num 1 then a
    else (num 1 +/ p */ (a -/ inverse (mod_num p a) a)) // a in
  let conjoin = end_itlist CONJ
  and is_closed tm = frees tm = []
  and is_ival tm = is_comb tm && is_const(rator tm) &&
                   fst(dest_const(rator tm)) = "ival" in
  fun p step leaf f ->
    let cong_tm = mk_comb(`int_mod`,mk_intconst p) in
    let cong x y = CLOSED_CONG_RULE
     (mk_comb(mk_binop `(==):int->int->(int->int->bool)->bool` x y,cong_tm))
    and reduce n = let r = mod_num n p in if r </ num 0 then r +/ p else r
    and coeff_conv = ONCE_DEPTH_CONV INVERSE_MOD_CONV THENC
                     DIMINDEX_INT_REDUCE_CONV in
    let value tm = reduce(dest_intconst(rand(concl(coeff_conv tm)))) in
    let last_step w = CONJUNCT1(step w) in
    let step_of w = rand(rator(concl(last_step w))) in
    (* The inputs that a word depends on; those of a butterfly are disjoint. *)
    let inputs = ref undefined in
    let rec inputs_of w =
      try apply (!inputs) w with Failure _ ->
      let e = step_of w in
      let l = if is_ival e && rand e = w then [w] else inputs_of_terms e in
      inputs := (w |-> l) (!inputs); l
    and inputs_of_terms e =
      flat(map (inputs_of o rand)
               (find_terms (fun t -> is_ival t && not(is_closed t)) e)) in
    let doubled = ref undefined and sums = ref undefined in
    let double (m,s,t,r as node) =
      try apply (!doubled) node with Failure _ ->
      let dbl n = NUM_MULT_CONV(mk_binop `( * ):num->num->num` `2`
                                         (mk_small_numeral n))
      and rtm = mk_intconst r in
      let th = double_rule(conjoin
       [dbl (m / 2); dbl s;
        NUM_ADD_CONV(mk_binop `(+):num->num->num`
                      (mk_small_numeral t) (mk_small_numeral s));
        cong (mk_binop `( * ):int->int->int` rtm rtm)
             (mk_intconst(reduce(r */ r)))]) in
      let th' = INST [f,`f:num->int`] th in
      doubled := (node |-> th') (!doubled); th' in
    let rec sum_rule e k (m,s,t,r as node) =
      if is_ival e then
        let w = rand e in
        try apply (!sums) (w,k,node) with Failure _ ->
        let e' = step_of w in
        let th =
          if e' <> e then
            trans_rule(CONJ (last_step w) (sum_rule e' k node))
          else if m = 1 && k =/ num 1 then
            INST [mk_small_numeral s,`s:num`; mk_intconst r,`r:int`;
                  mk_intconst p,`p:int`]
             (leaf_rule (leaf t))
          else failwith "LAYERED_SUM_RULE: input is not a leaf" in
        sums := ((w,k,node) |-> th) (!sums); th
      else
      let op,x,y = match e with
          Comb(Comb(Const(op,_),x),y) -> op,x,y
        | _ -> failwith "LAYERED_SUM_RULE: unexpected operation" in
      if op = "int_mul" then
        let c,x,rule = if is_closed x then x,y,scale_rule
                       else y,x,scale_rule' in
        let k' = reduce(k */ inverse (value c) p) in
        rule(CONJ (cong (mk_binop `( * ):int->int->int` c (mk_intconst k'))
                        (mk_intconst k))
                  (sum_rule x k' node))
      else
        (* The summand x has either the first half of the terms or the second,
           with one more factor r. *)
        let ktm = mk_intconst k and r2 = reduce(r */ r) in
        let kr_tm = mk_binop `( * ):int->int->int` ktm (mk_intconst r) in
        let c = reduce(k */ r) and c' = reduce(minus_num(k */ r))
        and d = reduce(minus_num k)
        and first = (m / 2,2 * s,t,r2) and second = (m / 2,2 * s,t + s,r2)
        and first_input = rand(rand(concl(leaf t))) in
        let x_is_first = mem first_input (inputs_of_terms x) in
        (match op,x_is_first with
           "int_add",true -> add_rule(conjoin
             [double node; cong kr_tm (mk_intconst c);
              sum_rule x k first; sum_rule y c second])
         | "int_add",false -> add_rule'(conjoin
             [double node; cong kr_tm (mk_intconst c);
              sum_rule x c second; sum_rule y k first])
         | "int_sub",true -> sub_rule(conjoin
             [double node; cong kr_tm (mk_intconst(minus_num c'));
              sum_rule x k first; sum_rule y c' second])
         | "int_sub",false -> sub_rule'(conjoin
             [double node; cong kr_tm (mk_intconst c);
              cong ktm (mk_intconst(minus_num d));
              sum_rule x c second; sum_rule y d first])
         | _ -> failwith "LAYERED_SUM_RULE: unexpected operation") in
    fun w -> sum_rule (mk_comb(rator(lhand(rator(concl(last_step w)))),w));;

(* ------------------------------------------------------------------------- *)
(* From a specification to such a sum. `th` states the specification as      *)
(*                                                                           *)
(*   |- spec f k = (c * strided_sum g n s t r) rem p                         *)
(*                                                                           *)
(* for a variable k, and `eqs` are equations that evaluate the index         *)
(* functions in it. LAYERED_TRANSFORM_RULE p step th eqs proves goals        *)
(* (ival w == spec f k) (mod p) for a numeral k.                             *)
(* ------------------------------------------------------------------------- *)

let LAYERED_TRANSFORM_RULE =
  let reduce_rule = MATCH_MP(prove
   (`x = (c * strided_sum f m s t r) rem p /\
     (c == c') (mod p) /\ (r == r') (mod p)
     ==> (x == c' * strided_sum f m s t r') (mod p)`,
    STRIP_TAC THEN ASM_REWRITE_TAC[GSYM INT_REM_EQ; INT_REM_REM] THEN
    REWRITE_TAC[INT_REM_EQ] THEN MATCH_MP_TAC INT_CONG_MUL THEN
    ASM_SIMP_TAC[STRIDED_SUM_CONG]))
  and trans_rule = MATCH_MP(INTEGER_RULE
   `(x == z) (mod p) /\ (y == z) (mod p) ==> (x:int == y) (mod p)`)
  and mul_rule = MATCH_MP(INTEGER_RULE
   `(x:int == x') (mod p) /\ (y == y') (mod p) /\ (x' * y' == z) (mod p)
    ==> (x * y:int == z) (mod p)`)
  and power_conv =
    GEN_REWRITE_CONV I [GSYM INT_REM_EQ] THENC
    LAND_CONV(GEN_REWRITE_CONV DEPTH_CONV [INT_OF_NUM_POW; INT_OF_NUM_REM] THENC
              RAND_CONV EXP_MOD_CONV) THENC
    DIMINDEX_INT_REDUCE_CONV in
  fun p step th eqs ->
    let modulus = mk_comb(`int_mod`,mk_intconst p) in
    let cong x n =
      list_mk_comb(`(==):int->int->(int->int->bool)->bool`,
                   [x; mk_intconst n; modulus]) in
    (* |- (tm == &n) (mod p) for a product of constants and their powers *)
    let rec const_rule tm =
      let value th = dest_intconst(rand(rator(concl th))) in
      match tm with
        Comb(Comb(Const("int_mul",_),x),y) ->
          let thx = const_rule x and thy = const_rule y in
          let n = mod_num (value thx */ value thy) p
          and xy = mk_binop `( * ):int->int->int` (rand(rator(concl thx)))
                                                  (rand(rator(concl thy))) in
          mul_rule(CONJ thx (CONJ thy (CLOSED_CONG_RULE(cong xy n))))
      | Comb(Comb(Const("int_pow",_),x),e) ->
          let n = mod_num (dest_intconst x **/ dest_numeral e) p in
          EQT_ELIM(power_conv (cong tm n))
      | _ -> CLOSED_CONG_RULE (cong tm (mod_num (dest_intconst tm) p)) in
    let index_conv = NUM_REDUCE_CONV THENC
                     REWRITE_CONV eqs THENC NUM_REDUCE_CONV in
    let leaf_conv = TRY_CONV BETA_CONV THENC index_conv THENC
                    REWRITE_CONV[o_THM] in
    let rules = ref undefined in
    let layers f =
      try apply (!rules) f with Failure _ ->
      let rule = LAYERED_SUM_RULE p step
        (fun t -> leaf_conv (mk_comb(f,mk_small_numeral t))) f in
      rules := (f |-> rule) (!rules); rule in
    fun goal ->
      let w = rand(lhand(rator goal)) and spec = rand(rator goal) in
      let th1 = CONV_RULE (RAND_CONV index_conv) (PART_MATCH lhand th spec) in
      let c,sum = dest_binop `( * ):int->int->int` (lhand(rand(concl th1))) in
      let thc = const_rule c and thr = const_rule (rand sum) in
      let th2 = reduce_rule(CONJ th1 (CONJ thc thr)) in
      let k,sum' = dest_binop `( * ):int->int->int` (rand(rator(concl th2))) in
      (match snd(strip_comb sum') with
         [f;m;s;t;r] ->
           trans_rule(CONJ
            (layers f w (dest_intconst k)
              (dest_small_numeral m,dest_small_numeral s,
               dest_small_numeral t,dest_intconst r))
            th2)
       | _ -> failwith "LAYERED_TRANSFORM_RULE");;

(* ------------------------------------------------------------------------- *)
(* Solve (ival w == spec f k) (mod p) /\ l <= ival w /\ ival w <= u.         *)
(* ------------------------------------------------------------------------- *)

let LAYERED_TRANSFORM_TAC p step th eqs =
  let rule = LAYERED_TRANSFORM_RULE p step th eqs in
  fun (asl,w as gl) ->
    let goal = lhand w in
    (CONJ_TAC THENL
      [ACCEPT_TAC(rule goal);
       MP_TAC(CONJUNCT2(step(rand(lhand(rator goal))))) THEN
       MATCH_MP_TAC(INT_ARITH
        `l':int <= l /\ u <= u'
         ==> l <= x /\ x <= u ==> l' <= x /\ x <= u'`) THEN
       CONV_TAC INT_REDUCE_CONV]) gl;;
