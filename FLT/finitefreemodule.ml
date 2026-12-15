(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

type_invention_error := false;;
needs "Library/pidmodules.ml";;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The rank.                                                                 *)
(* ------------------------------------------------------------------------- *)

let FINITE_FREE_MODULE_BASIS_CARD = prove
 (`!r (M:B group#(A->B->B)) b.
        ~(ring_1 r = ring_0 r) /\ module r M /\ finite_free_module r M /\
        module_basis r M b
        ==> FINITE b /\ CARD b = module_dimension r M`,
  REWRITE_TAC[FORALL_PAIR_THM; finite_free_module] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_SMT_TAC[MODULE_BASIS_FINITE_CARD; MODULE_DIMENSION_FINITE_BASIS]);;
