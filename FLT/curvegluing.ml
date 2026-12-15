(* Pruned for this repository: 1 of the 7 theorems of this file is kept.     *)

needs "FLT/curvemaps.ml";;

(* ------------------------------------------------------------------------- *)
(* Values at degree-1 places                                                 *)
(* ------------------------------------------------------------------------- *)

(* At a degree-1 place, for y in w, the residue condition y = h b \/ &0 <    *)
(* curve_ord l w (ring_sub l y (h b)) is curve_eval y = b                    *)
let CURVE_HAS_VALUE_EVAL_DEGREE_ONE = prove
 (`!k l (h:A->B) w y b.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ y IN w /\ b IN ring_carrier k
        ==> ((y = h b \/ &0 < curve_ord l w (ring_sub l y (h b))) <=>
             curve_eval (k,l) h w y = b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`;
                 `b:A`] CURVE_HAS_VALUE_EVAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]]);;
