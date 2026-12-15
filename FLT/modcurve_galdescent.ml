(* ========================================================================= *)
(* The arithmetic Galois action. The action of a ring automorphism sg of l   *)
(* on laurent_base_change (rational_field,l) h f0 is laurent_coeffmap (l,l)  *)
(* sg. LAURENT_ARITHMETIC_GALOIS_COEFFEMB: it fixes the coefficient          *)
(* embedding laurent_coeffmap (rational_field,l) h x of every x in f0.       *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "FLT/modcurve_x0.ml";;

(* ------------------------------------------------------------------------- *)
(* The arithmetic Galois action laurent_coeffmap (l,l) sg.                   *)
(* ------------------------------------------------------------------------- *)

let LAURENT_ARITHMETIC_GALOIS_COEFFEMB = prove
 (`!(l:B ring) (h:real->B) f0 sg x.
        field l /\ ring_homomorphism(rational_field,l) h /\
        ring_carrier f0 subfield_of laurent_field rational_field /\
        ring_automorphism l sg /\ x IN ring_carrier f0
        ==> laurent_coeffmap (l,l) sg
              (laurent_coeffmap (rational_field,l) h x) =
            laurent_coeffmap (rational_field,l) h x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC FIELD_RATIONAL_FIELD THEN
  SUBGOAL_THEN `ring_homomorphism(l:B ring,l) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `x IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier rational_field
        ==> (sg:B->B)((h:real->B) z) = h z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(sg:B->B) o (h:real->B)`; `h:real->B`;
                   `rational_field`; `l:B ring`; `{}:real->bool`]
      RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
    REWRITE_TAC[MC_RATIONAL_FIELD_PRIME; NOT_IN_EMPTY; o_THM;
                FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `l:B ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_COEFF_IN_CARRIER]);;
