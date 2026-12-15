(* Pruned for this repository: 1 of the 22 theorems of this file is kept.    *)

needs "FLT/mf_eis2basis.ml";;
let mf_eishecke_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

let HECKEW_WT_EQ = prove
 (`!wt wt' n k f z.
        (!a. a divides n ==> wt a = wt' a)
        ==> heckew wt n k f z = heckew wt' n k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckew] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_HECKE_MATRICES] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `a * d:num = n` THEN CONV_TAC NUMBER_RULE);;

the_interface := mf_eishecke_saved_interface;;
