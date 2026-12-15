(* Pruned for this repository: 4 of the 10 theorems of this file are kept.   *)

needs "FLT/curveintmodel.ml";;
needs "FLT/curvekahler.ml";;
needs "FLT/curveweil.ml";;
needs "FLT/integralfinite.ml";;

(* A function with its only pole at a given place p (k algebraically closed, *)
(* l finitely generated)                                                     *)
let CURVE_POLE_ONLY_AT_ALGCLOSED = prove
 (`!k l (h:A->B) p.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        curve_place (k,l) h p
        ==> ?f. f IN ring_carrier l /\ ~(f IN p) /\
                !w. curve_place (k,l) h w /\ ~(w = p) ==> f IN w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`]
    CURVE_POLE_ONLY_AT_PERFECT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_CONSTANTS_BASE_ALGCLOSED_TRANSCENDENTAL THEN
  EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integral closure of k[t] is a Dedekind domain                         *)
(* ------------------------------------------------------------------------- *)

(* k[t] inside l is a PID for t transcendental over k (evaluation at t is an *)
(* isomorphism from k[X])                                                    *)
let SUBRING_ADJOIN_TRANSCENDENTAL_PID = prove
 (`!k l (h:A->B) t.
        field_extension (k,l) h /\ transcendental_over (k,l) h t
        ==> PID(subring_generated l (t INSERT IMAGE h (ring_carrier k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
                 `subring_generated (l:B ring)
                    (t INSERT IMAGE (h:A->B) (ring_carrier k))`]
    ISOMORPHIC_RING_PIDNESS) THEN
  ASM_SIMP_TAC[PID_POLY_RING] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[isomorphic_ring] THEN
  EXISTS_TAC `poly_extend ((k:A ring),(l:B ring)) h (\v:1. t)` THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `t:B`]
    IMAGE_POLY_EXTEND_1) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `subring_generated (l:B ring) (t INSERT IMAGE (h:A->B) (ring_carrier k)) =
    subring_generated l
     (ring_image (poly_ring k (:1),l) (poly_extend (k,l) h (\v:1. t)))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ring_image; SUBRING_GENERATED_BY_SUBRING_GENERATED];
    REWRITE_TAC[RING_ISOMORPHISM_ONTO_IMAGE]] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    X_GEN_TAC `p:(1->num)->A` THEN STRIP_TAC THEN
    MATCH_MP_TAC TRANSCENDENTAL_POLY_EXTEND_EQ_RING_0 THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`; `t:B`] THEN
    ASM_REWRITE_TAC[]]);;

(* The integral closure of k[t] in l, for l finite and separable over k(t),  *)
(* is a Dedekind domain with field of fractions l                            *)
let CURVE_INTEGRAL_CLOSURE_ADJOIN_DEDEKIND = prove
 (`!k l (h:A->B) t.
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        finite_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I
        ==> dedekind_domain
             (subring_generated l
               {y | integral_element
                     (subring_generated l (t INSERT IMAGE h (ring_carrier k)),
                      l) I y}) /\
            field_of_fractions
             (subring_generated l
               {y | integral_element
                     (subring_generated l (t INSERT IMAGE h (ring_carrier k)),
                      l) I y},l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_of_fractions
     (subring_generated (l:B ring) (t INSERT IMAGE (h:A->B) (ring_carrier k)),
      subfield_generated l (t INSERT IMAGE h (ring_carrier k))) I`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_OF_FRACTIONS_SUBFIELD_GENERATED]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (l:B ring)
        (t INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `subfield_generated (l:B ring)
        (t INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`; `I:B->B`; `I:B->B`] DEDEKIND_INTEGRAL_CLOSURE) THEN
    REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[PID_IMP_DEDEKIND; SUBRING_ADJOIN_TRANSCENDENTAL_PID];
    MP_TAC(ISPECL
     [`subring_generated (l:B ring)
        (t INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `subfield_generated (l:B ring)
        (t INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`; `I:B->B`; `I:B->B`] FIELD_OF_FRACTIONS_INTEGRAL_CLOSURE) THEN
    REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]]);;

(* ------------------------------------------------------------------------- *)
(* Maximal ideals and places                                                 *)
(* ------------------------------------------------------------------------- *)

(* In a place w, an element is 0 or a nonunit iff it is 0 or has positive    *)
(* order                                                                     *)
let CURVE_PLACE_NONUNIT_ORD = prove
 (`!k l (h:A->B) w y.
        curve_place (k,l) h w /\ y IN w
        ==> ((y = ring_0 l \/ ~(ring_inv l y IN w)) <=>
             (y = ring_0 l \/ &0 < curve_ord l w y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
     `{z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`; `y:B`]
    CURVE_PLACE_IDEAL_ORD) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL th])
      THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;
