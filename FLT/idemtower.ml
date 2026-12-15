(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

needs "ANT/ideal_arith.ml";;

let idemtower_saved_interface = !the_interface;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* FINITE_QUOTIENT_REPRESENTATIVES: if the quotient of r by an ideal i is    *)
(* finite, every subset s of r has a finite subset t such that every element *)
(* of s is congruent modulo i to an element of t (general lemma).            *)
(* ------------------------------------------------------------------------- *)

let FINITE_QUOTIENT_REPRESENTATIVES = prove
 (`!r (i:A->bool) s.
        ring_ideal r i /\ FINITE(ring_carrier(quotient_ring r i)) /\
        s SUBSET ring_carrier r
        ==> ?t. FINITE t /\ t SUBSET s /\
                !x. x IN s ==> ?y. y IN t /\ ring_sub r x y IN i`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (\c. @y:A. y IN s /\ ring_coset r i y = c)
                    (IMAGE (ring_coset r (i:A->bool)) s)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(quotient_ring r (i:A->bool))` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN ASM SET_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `?y:A. y IN s /\ ring_coset r i y = ring_coset r i x`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?y:A. y IN s /\ ring_coset r i y = ring_coset r i x`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    ABBREV_TAC `z = @y:A. y IN s /\ ring_coset r i y = ring_coset r i x` THEN
    STRIP_TAC THEN EXISTS_TAC `z:A` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_coset r (i:A->bool) x` THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `i:A->bool`; `x:A`; `z:A`] RING_COSET_EQ) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]]);;

prioritize_real();;

the_interface := idemtower_saved_interface;;
