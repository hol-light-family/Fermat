(* Pruned for this repository: 4 of the 103 theorems of this file are kept.  *)

needs "Library/floor.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/matrix_groups.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/nf_valuation.ml";;
needs "FLT/adeles.ml";;
needs "Library/rational_field.ml";;

(* ------------------------------------------------------------------------- *)
(* Components and congruences of finite adeles. For a Dedekind domain r and  *)
(* a nonzero prime P, the P-component is a ring homomorphism from the finite *)
(* adeles to K_P (RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT). An integral     *)
(* adele is congruent to an element of r modulo any nonzero d IN r           *)
(* (INTEGRAL_FINITE_ADELES_CONGRUENCE): apply FINITE_ADELE_APPROXIMATION to  *)
(* a/d, and FINITE_ADELE_MAP_INTEGRAL shows that the approximating element   *)
(* is integral. For Q, the images of the integers are integral               *)
(* (FINITE_ADELE_MAP_INTEGER).                                               *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT = prove
 (`!r P:A->bool.
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> ring_homomorphism(finite_adele_ring r,
                              fraction_ring(adic_completion_ring r P))
                             (\a. a P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_adele_ring] THEN
  MATCH_MP_TAC(REWRITE_RULE[]
   (ISPEC `\P:A->bool. fraction_ring(adic_completion_ring r P)`
     RING_HOMOMORPHISM_RESTRICTED_PRODUCT_PROJECTION)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

let INTEGRAL_FINITE_ADELES_CONGRUENCE = prove
 (`!r k (h:A->B) a d.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        a IN integral_finite_adeles r /\ d IN ring_carrier r /\
        ~(d = ring_0 r)
        ==> ?x b. x IN ring_carrier r /\ b IN integral_finite_adeles r /\
                  a = ring_add (finite_adele_ring r)
                       (finite_adele_map (r,k) h (h x))
                       (ring_mul (finite_adele_ring r)
                         (finite_adele_map (r,k) h (h d)) b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `(h:A->B) d IN ring_carrier k /\ ring_inv k (h d) IN ring_carrier k /\
    ring_mul k (h d) (ring_inv k (h d)) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(h:A->B) d IN ring_carrier k /\ ~(h d = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
      ASM_SMT_TAC[FIELD_UNIT; RING_INV; RING_MUL_RINV]];
    ALL_TAC] THEN
  ABBREV_TAC `e = finite_adele_map (r,k) (h:A->B)` THEN
  ABBREV_TAC `u = ring_inv k ((h:A->B) d)` THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k
        ==> (e:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool) x IN
            ring_carrier(finite_adele_ring r)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(finite_adele_ring r)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`;
    `ring_mul (finite_adele_ring r)
       (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
       ((e:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool) u)`]
   FINITE_ADELE_APPROXIMATION) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring r)
     ((e:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool)((h:A->B) d))
     (e u) = ring_1 (finite_adele_ring r) /\
    e(ring_mul k (h d) y) = ring_mul (finite_adele_ring r) (e(h d)) (e y)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `ring_homomorphism (k,finite_adele_ring r)
       (e:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
    DISCH_THEN(fun th ->
     ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                  MATCH_MP RING_HOMOMORPHISM_1 th]);
    ALL_TAC] THEN
  ABBREV_TAC
   `b = ring_sub (finite_adele_ring r)
         (ring_mul (finite_adele_ring r)
           (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
           ((e:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool) u))
         (e y)` THEN
  SUBGOAL_THEN
   `(e:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (ring_mul k ((h:A->B) d) y) =
    ring_sub (finite_adele_ring r) a
     (ring_mul (finite_adele_ring r) (e(h d)) b)`
  (LABEL_TAC "bid") THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "b" THEN
    UNDISCH_TAC
     `ring_mul (finite_adele_ring r)
       ((e:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool)((h:A->B) d))
       (e u) = ring_1 (finite_adele_ring r)` THEN
    SUBGOAL_THEN
     `(e:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool)((h:A->B) d) IN
      ring_carrier(finite_adele_ring r) /\
      e u IN ring_carrier(finite_adele_ring r) /\
      e y IN ring_carrier(finite_adele_ring r)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier(finite_adele_ring r)` THEN
    SPEC_TAC(`finite_adele_ring(r:A ring)`,
             `R:((A->bool)->(num->A->bool)#(num->A->bool)->bool)ring`) THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool)((h:A->B) d) IN
    integral_finite_adeles r`
  ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_MAP_INTEGRAL o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k ((h:A->B) d) y IN IMAGE h (ring_carrier r)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`;
                   `ring_mul k ((h:A->B) d) y`] FINITE_ADELE_MAP_INTEGRAL) THEN
    REWRITE_TAC[ASSUME
     `finite_adele_map (r,k) (h:A->B) =
      (e:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REMOVE_THEN "bid" SUBST1_TAC THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC
   [`x:A`;
    `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `(h:A->B) x`)) THEN
  REMOVE_THEN "bid" SUBST1_TAC THEN
  SUBGOAL_THEN
   `(e:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool)((h:A->B) d) IN
    ring_carrier(finite_adele_ring r) /\
    b IN ring_carrier(finite_adele_ring r)`
  MP_TAC THENL [ASM_SIMP_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(finite_adele_ring r)` THEN
  SPEC_TAC(`finite_adele_ring(r:A ring)`,
           `R:((A->bool)->(num->A->bool)#(num->A->bool)->bool)ring`) THEN
  CONV_TAC RING_RULE);;

let RATIONAL_FIELD_ADELIC = prove
 (`dedekind_domain(ring_of_integers rational_field) /\
   field_of_fractions(ring_of_integers rational_field,rational_field) I /\
   ring_homomorphism
    (rational_field,finite_adele_ring(ring_of_integers rational_field))
    (finite_adele_map(ring_of_integers rational_field,rational_field) I) /\
   (!v. prime_ideal (ring_of_integers rational_field) v /\
        ~(v = {ring_0(ring_of_integers rational_field)})
        ==> ring_homomorphism
             (rational_field,
              fraction_ring
               (adic_completion_ring (ring_of_integers rational_field) v))
             (\x. finite_adele_map
                   (ring_of_integers rational_field,rational_field) I x v))`,
  SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD;
           NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FINITE_ADELE_MAP THEN
    SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD;
             NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    REPEAT STRIP_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `v:real->bool`]
    RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_homomorphism
     (rational_field,finite_adele_ring(ring_of_integers rational_field))
     (finite_adele_map(ring_of_integers rational_field,rational_field) I)` THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[o_DEF]);;

let FINITE_ADELE_MAP_INTEGER = prove
 (`!x. integer x
       ==> finite_adele_map
            (ring_of_integers rational_field,rational_field) I x IN
           integral_finite_adeles(ring_of_integers rational_field)`,
  REPEAT STRIP_TAC THEN MP_TAC RATIONAL_FIELD_ADELIC THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_MAP_INTEGRAL o snd) THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_INTEGER] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[IMAGE_I; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT]);;
