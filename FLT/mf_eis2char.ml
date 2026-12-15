(* Pruned for this repository: 1 of the 50 theorems of this file is kept.    *)

needs "FLT/mf_eis2.ml";;
let mf_eis2char_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

let USUMS_ZERO = prove
 (`!s:A->bool. ((\x. Cx(&0)) family_sums (Cx(&0))) s`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `{}:A->bool`; `\x:A. Cx(&0)`; `Cx(&0)`]
    FAMILY_SUMS_SUPERSET) THEN
  REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY; COMPLEX_VEC_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`{}:A->bool`; `\x:A. Cx(&0)`] FAMILY_SUMS_FINITE) THEN
  REWRITE_TAC[FINITE_EMPTY; VSUM_CLAUSES; COMPLEX_VEC_0]);;

the_interface := mf_eis2char_saved_interface;;
