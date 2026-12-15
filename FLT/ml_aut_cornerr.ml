(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

let ml_aut_cornerr_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohparaeis.ml";;
type_invention_error := false;;
needs "FLT/iharacorner.ml";;
needs "FLT/twdiamond.ml";;
needs "FLT/cohpairing.ml";;
type_invention_error := false;;
needs "FLT/ml_p_refine_coh.ml";;

let ml_aut_cornerr_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Iterates of y |-> g y - c y do not see whether g is restricted to the     *)
(* carrier.                                                                  *)
(* ------------------------------------------------------------------------- *)

let MLCR_ITER_RESTRICTION = prove
 (`!(G:M group) (so:A->M->M) c (op:M->M) d x.
        (!y. y IN group_carrier G
             ==> op y IN group_carrier G /\ so c y IN group_carrier G) /\
        x IN group_carrier G
        ==> ITER d (\y. group_div G (RESTRICTION (group_carrier G) op y)
                                    (so c y)) x =
            ITER d (\y. group_div G (op y) (so c y)) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`group_carrier (G:M group)`;
    `\y:M. group_div G (RESTRICTION (group_carrier G) (op:M->M) y)
                       ((so:A->M->M) c y)`;
    `\y:M. group_div G ((op:M->M) y) ((so:A->M->M) c y)`;
    `d:num`; `x:M`] MLRC_ITER_EQ_ON) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:M` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_DIV]);;

(* ------------------------------------------------------------------------- *)
(* End of the file: the interface and the invention flag are restored.       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cornerr_saved_interface;;
type_invention_error := ml_aut_cornerr_saved_tie;;
