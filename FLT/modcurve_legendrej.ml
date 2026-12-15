(* Pruned for this repository: 1 of the 6 theorems of this file is kept.     *)

needs "Library/fieldtheory.ml";;

(* The definition.                                                           *)
let legendre_j = new_definition
 `!(t:A) (f:A ring).
    legendre_j f t =
    ring_div f
     (ring_mul f (ring_of_num f 256)
       (ring_pow f (ring_add f (ring_sub f (ring_pow f t 2) t) (ring_1 f)) 3))
     (ring_mul f (ring_pow f t 2) (ring_pow f (ring_sub f t (ring_1 f)) 2))`;;

let LEGENDRE_J_POLY_TAC =
  REPEAT((MATCH_MP_TAC RING_POLYNOMIAL_ADD ORELSE
          MATCH_MP_TAC RING_POLYNOMIAL_MUL ORELSE
          MATCH_MP_TAC RING_POLYNOMIAL_POW) THEN REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR];;

let LEGENDRE_J_EVAL_TAC =
  let hd tm = try fst(dest_const(repeat rator tm)) with Failure _ -> "" in
  let step (asl,w) =
    let tm = find_term (fun t -> hd t = "poly_eval" &&
      mem (hd (lhand t)) ["poly_add"; "poly_mul"; "poly_pow"]) w in
    let th = assoc (hd (lhand tm))
      ["poly_add",POLY_EVAL_ADD; "poly_mul",POLY_EVAL_MUL;
        "poly_pow",POLY_EVAL_POW] in
    (MP_TAC(PART_MATCH (lhand o rand) th tm) THEN ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN LEGENDRE_J_POLY_TAC;
       DISCH_THEN(fun th -> REWRITE_TAC[th])]) (asl,w) in
  REPEAT step;;

let EXISTS_LEGENDRE_J_EQ =
  let lj54a = prove
   (`!f:A ring a b c.
      algebraically_closed_field f /\
      a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f
      ==> ?u. u IN ring_carrier f /\
              ring_add f (ring_pow f u 3)
               (ring_add f (ring_mul f a (ring_pow f u 2))
                 (ring_add f (ring_mul f b (ring_pow f u 1)) c)) = ring_0 f`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN
     `!k z. z IN ring_carrier f
            ==> poly_deg f (poly_mul f (poly_const f z)
                  (poly_pow f (poly_var f one) k):(1->num)->A) <= k`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `poly_deg f (poly_const f z:(1->num)->A) +
                  poly_deg f (poly_pow f (poly_var f one) k:(1->num)->A)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC POLY_DEG_MUL_LE THEN
        ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_POW;
                     RING_POLYNOMIAL_VAR];
        REWRITE_TAC[POLY_DEG_CONST; POLY_DEG_VAR_POW] THEN
        COND_CASES_TAC THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_deg f (poly_add f
        (poly_mul f (poly_const f a) (poly_pow f (poly_var f one) 2))
        (poly_add f
          (poly_mul f (poly_const f b) (poly_pow f (poly_var f one) 1))
          (poly_const f c)):(1->num)->A) <= 2`
    ASSUME_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `MAX (poly_deg f (poly_mul f (poly_const f a) (poly_pow f
        (poly_var f one) 2):(1->num)->A))
        (poly_deg f (poly_add f (poly_mul f (poly_const f b) (poly_pow f
          (poly_var f one) 1))
          (poly_const f c):(1->num)->A))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC POLY_DEG_ADD_LE THEN
        ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_POW;
                     RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_MUL;
                     RING_POLYNOMIAL_ADD];
        ALL_TAC] THEN
      MATCH_MP_TAC(ARITH_RULE `a <= 2 /\ b <= 1 ==> MAX a b <= 2`) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `MAX (poly_deg f (poly_mul f (poly_const f b) (poly_pow f
        (poly_var f one) 1):(1->num)->A))
        (poly_deg f (poly_const f c:(1->num)->A))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC POLY_DEG_ADD_LE THEN
        ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_POW;
                     RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_MUL;
                     RING_POLYNOMIAL_ADD];
        ALL_TAC] THEN
      REWRITE_TAC[POLY_DEG_CONST] THEN
      MATCH_MP_TAC(ARITH_RULE `a <= 1 ==> MAX a 0 <= 1`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `poly_add f (poly_pow f (poly_var f one) 3)
       (poly_add f
        (poly_mul f (poly_const f a) (poly_pow f (poly_var f one) 2))
        (poly_add f
          (poly_mul f (poly_const f b) (poly_pow f (poly_var f one) 1))
          (poly_const f c))):(1->num)->A` o
      CONJUNCT2 o GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN CONJ_TAC THENL
       [LEGENDRE_J_POLY_TAC; ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_ADD o
        lhand o rand o snd) THEN
      REWRITE_TAC[POLY_DEG_VAR_POW] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN LEGENDRE_J_POLY_TAC THEN ASM_ARITH_TAC;
        DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th))) THEN
      LEGENDRE_J_EVAL_TAC THEN ASM_SIMP_TAC[POLY_EVAL_CONST; POLY_EVAL_VAR]]) in
  let lj54b = prove
   (`!f:A ring j h u d.
      field f /\ j IN ring_carrier f /\ h IN ring_carrier f /\
      u IN ring_carrier f /\ d IN ring_carrier f /\
      ring_mul f (ring_of_num f 2) h = ring_1 f /\
      ring_pow f d 2 = ring_add f (ring_1 f) (ring_mul f (ring_of_num f 4) u) /\
      ~(u = ring_0 f) /\
      ring_add f (ring_pow f u 3) (ring_add f (ring_mul f (ring_sub f
        (ring_of_num f 3) (ring_mul f (ring_pow f h 8) j)) (ring_pow f u 2))
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f u 1)) (ring_1
            f))) = ring_0 f
      ==> ring_mul f h (ring_add f (ring_1 f) d) IN ring_carrier f /\
          ~(ring_mul f h (ring_add f (ring_1 f) d) = ring_0 f) /\ ~(ring_mul f h
            (ring_add f (ring_1 f) d) = ring_1 f) /\
          legendre_j f (ring_mul f h (ring_add f (ring_1 f) d)) = j`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_sub (f:A ring) (ring_pow f (ring_mul f h (ring_add f
      (ring_1 f) d)) 2) (ring_mul f h (ring_add f (ring_1 f) d)) = u` ASSUME_TAC
        THENL
     [SUBGOAL_THEN
       `ring_sub (f:A ring) (ring_pow f (ring_mul f h (ring_add f (ring_1 f) d))
         2) (ring_mul f h (ring_add f (ring_1 f) d)) =
        ring_add f u (ring_add f (ring_mul f (ring_sub f (ring_mul f
          (ring_of_num f 2) h) (ring_1 f))
          (ring_add f (ring_add f h (ring_mul f h d))
            (ring_mul f u (ring_add f (ring_mul f (ring_of_num f 2) h) (ring_1
              f)))))
          (ring_mul f (ring_pow f h 2) (ring_sub f (ring_pow f d 2) (ring_add f
            (ring_1 f) (ring_mul f (ring_of_num f 4) u)))))` SUBST1_TAC THENL
       [RING_TAC; ASM_REWRITE_TAC[] THEN RING_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      DISCH_TAC THEN UNDISCH_TAC `~(u = ring_0 f:A)` THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> rand(concl th) = `u:A`))
        THEN
      ASM_REWRITE_TAC[] THEN RING_TAC;
      DISCH_TAC THEN UNDISCH_TAC `~(u = ring_0 f:A)` THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> rand(concl th) = `u:A`))
        THEN
      ASM_REWRITE_TAC[] THEN RING_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[legendre_j; ring_div] THEN
    SUBGOAL_THEN
     `ring_mul (f:A ring) (ring_pow f (ring_mul f h (ring_add f (ring_1 f) d))
       2) (ring_pow f (ring_sub f (ring_mul f h (ring_add f (ring_1 f) d))
         (ring_1 f)) 2) =
      ring_pow f (ring_sub f (ring_pow f (ring_mul f h (ring_add f (ring_1 f)
        d)) 2) (ring_mul f h (ring_add f (ring_1 f) d))) 2` SUBST1_TAC THENL
     [RING_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul (f:A ring) (ring_pow f u 2) (ring_inv f (ring_pow f u
      2)) = ring_1 f` ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [RING_CARRIER_TAC;
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (f:A ring) (ring_mul f (ring_of_num f 256)
        (ring_pow f (ring_add f u (ring_1 f)) 3)) (ring_inv f (ring_pow f u 2))
          =
      ring_add f (ring_mul f (ring_mul f (ring_of_num f 256) (ring_inv f
        (ring_pow f u 2))) (ring_add f (ring_pow f u 3) (ring_add f (ring_mul f
          (ring_sub f (ring_of_num f 3) (ring_mul f (ring_pow f h 8) j))
            (ring_pow f u 2)) (ring_add f (ring_mul f (ring_of_num f 3)
              (ring_pow f u 1)) (ring_1 f)))))
       (ring_mul f (ring_mul f (ring_pow f (ring_mul f (ring_of_num f 2) h) 8)
         j)
         (ring_mul f (ring_pow f u 2) (ring_inv f (ring_pow f u 2))))`
           SUBST1_TAC THENL
     [RING_TAC THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
      ASM_REWRITE_TAC[] THEN RING_TAC THEN REPEAT CONJ_TAC THEN
        RING_CARRIER_TAC]) in
  prove
   (`!(f:A ring) (j:A).
      algebraically_closed_field f /\ ~(ring_of_num f 2 = ring_0 f) /\
      j IN ring_carrier f
      ==> ?t. t IN ring_carrier f /\ ~(t = ring_0 f) /\ ~(t = ring_1 f) /\
              legendre_j f t = j`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
    MP_TAC(ISPECL [`f:A ring`;
      `ring_sub f (ring_of_num f 3)
        (ring_mul f (ring_pow f (ring_inv f (ring_of_num f 2)) 8) j):A`;
      `ring_of_num f 3:A`; `ring_1 f:A`] lj54a) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      RING_CARRIER_TAC;
                    ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`;
      `ring_add f (ring_1 f) (ring_mul f (ring_of_num f 4) u):A`; `2`]
      ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ] THEN RING_CARRIER_TAC; ALL_TAC]
      THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_mul f (ring_inv f (ring_of_num f 2)) (ring_add f (ring_1 f) d):A`
       THEN
    MP_TAC(ISPECL [`f:A ring`; `j:A`; `ring_inv f (ring_of_num f 2):A`; `u:A`;
                   `d:A`] lj54b) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
    TRY(MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[RING_OF_NUM] THEN
      NO_TAC) THEN
    DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(ring_1 f:A = ring_0 f)` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      try fst(dest_const(repeat rator (lhs(concl th)))) = "ring_add"
      with Failure _ -> false)) THEN
    RING_TAC THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;
