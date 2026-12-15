(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

needs "FLT/curvegaloiscover.ml";;

(* ------------------------------------------------------------------------- *)
(* k(t) inside a field                                                       *)
(* ------------------------------------------------------------------------- *)

(* a k-map from k(x) inside l to l' sending x to x', for x and x'            *)
(* transcendental (both k(x) and k(x') are k(X))                             *)
let CURVE_SUBFIELD_TRANSCENDENTAL_MAP = prove
 (`!k l l' (h:A->B) (h':A->C) x x'.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        field_extension (k,l') h' /\ transcendental_over (k,l') h' x'
        ==> ?f. ring_homomorphism
                 (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l')
                 f /\
                (!c. c IN ring_carrier k ==> f(h c) = h' c) /\
                f x = x'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:(((1->num)->A)#((1->num)->A)->bool)->B`
    (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1':B->(((1->num)->A)#((1->num)->A)->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h':A->C`; `x':C`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g2:(((1->num)->A)#((1->num)->A)->bool)->C`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_homomorphism (fraction_ring(poly_ring k (:1)),l')
      (g2:(((1->num)->A)#((1->num)->A)->bool)->C)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`g2:(((1->num)->A)#((1->num)->A)->bool)->C`;
                   `fraction_ring(poly_ring (k:A ring) (:1))`; `l':C ring`;
                   `ring_carrier(subfield_generated l'
                      ((x':C) INSERT IMAGE (h':A->C) (ring_carrier k)))`]
      RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN) THEN
    ASM_SIMP_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
                 RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  EXISTS_TAC `(g2:(((1->num)->A)#((1->num)->A)->bool)->C) o
              (g1':B->(((1->num)->A)#((1->num)->A)->bool))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring(poly_ring (k:A ring) (:1))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN
     `(h:A->B) c =
      (g1:(((1->num)->A)#((1->num)->A)->bool)->B)
       (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} (poly_const (k:A ring) c))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g1':B->(((1->num)->A)#((1->num)->A)->bool))
       ((g1:(((1->num)->A)#((1->num)->A)->bool)->B)
        (ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y}
         (poly_const (k:A ring) c))) =
      ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_const (k:A ring) c)`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN
      ASM_REWRITE_TAC[POLY_CONST];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[o_THM] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `x:B`)) THEN
    SUBGOAL_THEN
     `(g1':B->(((1->num)->A)#((1->num)->A)->bool))
       ((g1:(((1->num)->A)#((1->num)->A)->bool)->B)
        (ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y}
         (poly_var (k:A ring) one))) =
      ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_var (k:A ring) one)`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN
      ASM_REWRITE_TAC[POLY_VAR_UNIV];
      ASM_REWRITE_TAC[]]]);;
