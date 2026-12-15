(* Pruned for this repository: 1 of the 16 theorems of this file is kept.    *)

type_invention_error := false;;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "FLT/curveplace.ml";;
type_invention_error := true;;

let valuationsuptop_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A unit of a valuation subring p of l: x IN p, x <> 0 and inv x IN p.      *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_UNIT_INV_EQ = prove
 (`!(l:B ring) p x.
        valuation_subring l p
        ==> (ring_unit (subring_generated l p) x <=>
             x IN p /\ ~(x = ring_0 l) /\ ring_inv l x IN p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ring_unit; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_inv l x:B = y` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `ring_mul l (ring_0 l) y:B = ring_0 l` MP_TAC THENL
     [MATCH_MP_TAC RING_MUL_LZERO THEN ASM SET_TAC[];
      ASM_MESON_TAC[FIELD_NONTRIVIAL]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_inv l x:B` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN ASM SET_TAC[]]);;

the_interface := valuationsuptop_saved_interface;;
