(* Pruned for this repository: 1 of the 14 theorems of this file is kept.    *)

needs "FLT/ratfuncplaces.ml";;

(* The reduction map on av in the operations of l.                           *)
let VALUATION_SUBRING_REDUCTION_CLAUSES = prove
 (`!(l:A ring) av (kr:B ring) red.
        valuation_subring l av /\
        ring_homomorphism (subring_generated l av,kr) red
        ==> av subring_of l /\
            red(ring_0 l) = ring_0 kr /\ red(ring_1 l) = ring_1 kr /\
            (!x. x IN av ==> red x IN ring_carrier kr) /\
            (!x. x IN av ==> red(ring_neg l x) = ring_neg kr (red x)) /\
            (!x y. x IN av /\ y IN av
                   ==> red(ring_add l x y) = ring_add kr (red x) (red y)) /\
            (!x y. x IN av /\ y IN av
                   ==> red(ring_sub l x y) = ring_sub kr (red x) (red y)) /\
            (!x y. x IN av /\ y IN av
                   ==> red(ring_mul l x y) = ring_mul kr (red x) (red y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(av:A->bool) subring_of l` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  MP_TAC(ISPECL [`subring_generated l (av:A->bool)`; `kr:B ring`;
                 `red:A->B`] RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL [`subring_generated l (av:A->bool)`; `kr:B ring`;
                 `red:A->B`] RING_HOMOMORPHISM_1) THEN
  MP_TAC(ISPECL [`subring_generated l (av:A->bool)`; `kr:B ring`;
                 `red:A->B`] RING_HOMOMORPHISM_NEG) THEN
  MP_TAC(ISPECL [`subring_generated l (av:A->bool)`; `kr:B ring`;
                 `red:A->B`] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`subring_generated l (av:A->bool)`; `kr:B ring`;
                 `red:A->B`] RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL [`subring_generated l (av:A->bool)`; `kr:B ring`;
                 `red:A->B`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `subring_generated l (av:A->bool)` THEN ASM_REWRITE_TAC[]);;
