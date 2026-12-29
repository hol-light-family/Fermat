(* ========================================================================= *)
(* Lemmas on real series, on reflected intervals and derivatives, and on     *)
(* periodic functions of the argument beside Multivariate/realanalysis.ml.   *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

let REAL_TERM_LE_INFSUM_ALT = prove
 (`!(f:num->real) j.
        (!i. &0 <= f i) /\ real_summable (from 0) f
        ==> f j <= real_infsum (from 0) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:num->real`; `from 0`; `{j:num}`]
    REAL_PARTIAL_SUMS_LE_INFSUM_GEN) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_FROM; LE_0; SUM_SING]);;

