(* ========================================================================= *)
(* Supplements to the field of rational numbers rational_field of            *)
(* Library/fieldtheory.ml (the prime subfield subfield_generated real_ring   *)
(* {} of the reals). The theorems of HOL Light on it state the carrier as    *)
(* ring_carrier rational_field (RATIONAL_FIELD_CARRIER, IN_RATIONAL_FIELD of *)
(* ANT/numfield.ml); the forms here state it as the set of the rationals:    *)
(*                                                                           *)
(*   RATIONAL_FIELD_EXPLICIT: rational_field is the ring of the rationals    *)
(*   with the operations of the reals;                                       *)
(*   RATIONAL_FIELD_CLAUSES_ALT: RATIONAL_FIELD_CLAUSES with the carrier;    *)
(*   RATIONAL_FIELD_OPS_ALT: RATIONAL_FIELD_OPS with rational x for          *)
(*   x IN ring_carrier rational_field;                                       *)
(*   RATIONAL_FIELD_SUM_ALT: RATIONAL_FIELD_SUM for a finite sum of          *)
(*   rationals;                                                              *)
(*   RING_OF_INTEGERS_RATIONAL_FIELD_QUOTIENT_CHAR_ALT: the quotient of the  *)
(*   integers by a prime p has characteristic p.                             *)
(* ========================================================================= *)

needs "Library/floor.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/numfield.ml";;
needs "ANT/relative_split.ml";;

let RATIONAL_FIELD_EXPLICIT = prove
 (`rational_field = ring({x | rational x},&0,&1,( -- ),( + ),( * ))`,
  SUBGOAL_THEN
   `ring_operations rational_field =
    ring_carrier rational_field,ring_0 rational_field,ring_1 rational_field,
    ring_neg rational_field,ring_add rational_field,ring_mul rational_field`
  MP_TAC THENL
   [REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul;
                PAIR];
    REWRITE_TAC[RATIONAL_FIELD_CARRIER; RATIONAL_FIELD_CLAUSES] THEN
    DISCH_THEN(MP_TAC o AP_TERM `ring:(real->bool)#real#real#(real->real)#
                                     (real->real->real)#(real->real->real)
                                     ->real ring`) THEN
    REWRITE_TAC[CONJUNCT1 ring_tybij] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ; EXTENSION; IN_ELIM_THM] THEN
    REWRITE_TAC[IN]]);;

let RATIONAL_FIELD_CLAUSES_ALT = prove
 (`ring_carrier rational_field = {x | rational x} /\
   ring_0 rational_field = &0 /\
   ring_1 rational_field = &1 /\
   ring_neg rational_field = ( -- ) /\
   ring_add rational_field = ( + ) /\
   ring_mul rational_field = ( * )`,
  PURE_REWRITE_TAC
   [GSYM PAIR_EQ; ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul;
    BETA_THM; PAIR] THEN
  PURE_REWRITE_TAC[RATIONAL_FIELD_EXPLICIT; GSYM(CONJUNCT2 ring_tybij)] THEN
  REWRITE_TAC[IN_ELIM_THM; RATIONAL_CLOSED] THEN
  SIMP_TAC[RATIONAL_CLOSED] THEN CONV_TAC REAL_RING);;

let RATIONAL_FIELD_OPS_ALT = prove
 (`(!x y. ring_sub rational_field x y = x - y) /\
   (!x n. ring_pow rational_field x n = x pow n) /\
   (!n. ring_of_num rational_field n = &n) /\
   (!x. rational x ==> ring_inv rational_field x = inv x) /\
   (!x y. rational y ==> ring_div rational_field x y = x / y)`,
  REWRITE_TAC[ring_sub; RATIONAL_FIELD_CLAUSES_ALT; real_sub] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_pow; real_pow; RATIONAL_FIELD_CLAUSES_ALT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_of_num; RATIONAL_FIELD_CLAUSES_ALT; GSYM REAL_OF_NUM_SUC;
                    REAL_ADD_SYM];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `x:real = &0` THENL
     [ASM_REWRITE_TAC[REAL_INV_0] THEN
      REWRITE_TAC[GSYM RATIONAL_FIELD_CLAUSES_ALT; RING_INV_0];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_LINV_UNIQUE THEN
    REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES_ALT] THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_MUL_LINV];
    SIMP_TAC[ring_div; real_div; RATIONAL_FIELD_CLAUSES_ALT]]);;

let RATIONAL_FIELD_SUM_ALT = prove
 (`!s (f:K->real).
        FINITE s /\ (!i. i IN s ==> rational(f i))
        ==> ring_sum rational_field s f = sum s f`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; SUM_CLAUSES; FORALL_IN_INSERT] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES_ALT] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

let RING_OF_INTEGERS_RATIONAL_FIELD_QUOTIENT_CHAR_ALT = prove
 (`!p. prime p
       ==> ring_char(quotient_ring (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field)
               {&p:real})) = p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. ring_of_num (ring_of_integers rational_field) n = &n`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_of_num;
                    RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES] THEN
    REWRITE_TAC[REAL_OF_NUM_SUC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_char(quotient_ring (ring_of_integers rational_field)
          (ideal_generated (ring_of_integers rational_field) {&p:real}))
        divides n <=> p divides n`
  MP_TAC THENL
   [GEN_TAC THEN
    SIMP_TAC[RING_CHAR_QUOTIENT_RING_DIVIDES; RING_IDEAL_IDEAL_GENERATED] THEN
    SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ;
             RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED] THEN
    ASM_REWRITE_TAC[ring_divides; RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES;
                    RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED;
                    divides] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `&0 <= (z:real)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`&p:real`; `z:real`] (CONJUNCT1 REAL_LE_MUL_EQ)) THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LT; REAL_POS] THEN
        ASM_MESON_TAC[PRIME_IMP_NZ; LT_NZ; REAL_POS];
        ALL_TAC] THEN
      MP_TAC(SPEC `z:real` INTEGER_POS) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
      EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL];
      DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
      EXISTS_TAC `&m:real` THEN
      REWRITE_TAC[INTEGER_CLOSED; REAL_OF_NUM_MUL]];
    MESON_TAC[DIVIDES_ANTISYM; DIVIDES_REFL]]);;
