(* Pruned for this repository: 2 of the 27 theorems of this file are kept.   *)

needs "FLT/mf_newform_level.ml";;
let mf_poincare_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

let JFAC_CD = prove
 (`!A z. automorphy_factor A z =
         Cx(real_of_int(A$2$1)) * z + Cx(real_of_int(A$2$2))`,
  REWRITE_TAC[FORALL_MAT2; AUTOMORPHY_FACTOR_MAT2; RING_MAT2_COMPONENT]);;

let USUM_COMPLEX_LMUL = prove
 (`!s f:A->complex c. family_summable s f ==> family_sum s (\x. c * f x) = c *
  family_sum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_SIMP_TAC[USUMS_USUM]);;

the_interface := mf_poincare_saved_interface;;
