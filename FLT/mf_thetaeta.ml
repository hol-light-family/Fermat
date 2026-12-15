(* Pruned for this repository: 1 of the 7 theorems of this file is kept.     *)

needs "FLT/mf_theta.ml";;
let mf_thetaeta_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Dedekind eta function.                                                *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_GAMMA0_DEDEKIND_ETA_POW_24 = prove
 (`!N. ~(N = 0)
      ==> cusp_form 12 (congruence_subgroup_0 N)
          (\z. modular_eta(Cx(&N) * z) pow 24)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_ETA_POW_24] THEN
  MP_TAC(SPECL [`12`; `1`; `N:num`; `modular_discriminant`]
         MODULAR_FORM_LEVEL_RAISE) THEN
  ASM_REWRITE_TAC[GAMMA0_1; DELTA_CUSP_FORM; MULT_CLAUSES] THEN MESON_TAC[]);;

the_interface := mf_thetaeta_saved_interface;;
