(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

needs "FLT/curvebcgenus.ml";;

(* ------------------------------------------------------------------------- *)
(* Coefficients of images of frags                                           *)
(* ------------------------------------------------------------------------- *)

(* the coefficient of the image of d along f at y is a sum over the support  *)
(* of d                                                                      *)
let DEST_FRAG_EXTEND_FRAG_OF_SUM = prove
 (`!(f:A->B) d y.
        dest_frag (frag_extend (\x. frag_of (f x)) d) y =
        isum (frag_support d) (\x. if f x = y then dest_frag d x else &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[frag_extend] THEN
  SIMP_TAC[DEST_FRAG_SUM; FINITE_FRAG_SUPPORT] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
  ASM_CASES_TAC `(f:A->B) x = y` THEN
  ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_RZERO]);;
