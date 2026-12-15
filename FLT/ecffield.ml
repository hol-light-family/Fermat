(* Pruned for this repository: 1 of the 65 theorems of this file is kept.    *)

needs "FLT/curvegenus.ml";;
needs "Library/group_cohomology.ml";;
needs "Elliptic/hasse.ml";;

(* This file assumes Elliptic's real priority. The caller's interface is  *)
(* saved here and restored at the end of the file: num first, so that a   *)
(* symbol without a real instance (divides, coprime, gcd) takes num       *)
(* whatever the caller's priority.                                        *)
let agport_ecffield_iface = !the_interface;;
prioritize_num();;
prioritize_real();;

new_type_abbrev("ecR",`:((1->num)->A)#((1->num)->A)`);;
new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* at a pole of a transcendental x, ord u(x) = deg u * ord x *)
let CURVE_ORD_POLY_AT_POLE = prove
 (`!k l (h:A->B) w xx q.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        transcendental_over (k,l) h xx /\ curve_ord l w xx < &0 /\
        q IN ring_carrier(poly_ring k (:1)) /\
        ~(q = ring_0(poly_ring k (:1)))
        ==> ~(poly_extend (k,l) h (\j. xx) q = ring_0 l) /\
            curve_ord l w (poly_extend (k,l) h (\j. xx) q) =
            &(poly_deg k q) * curve_ord l w xx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `transcendental_over (k,l) (h:A->B) xx` THEN
    REWRITE_TAC[transcendental_over; algebraic_over] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(xx:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (xx:B) < &0` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `\j:1. (xx:B)`;
                 `q:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CURVE_ORD_POLY_NEG THEN ASM_REWRITE_TAC[]);;

remove_type_abbrev "ecR";;
remove_type_abbrev "ecL";;

(* The caller's interface again.                                           *)
the_interface := agport_ecffield_iface;;
