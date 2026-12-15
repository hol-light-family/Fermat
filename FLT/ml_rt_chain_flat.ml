(* Pruned for this repository: none of the 6 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

let ml_rt_chain_flat_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain_rungs.ml";;

let ml_rt_chain_flat_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* exth = |- ?vs. P and th = .., P |- C with no variable of vs free in C or  *)
(* in the other hypotheses: |- C.                                            *)

let rec mljf_chooses (vs:term list) (exth:thm) (th:thm) =
  match vs with
    [] -> PROVE_HYP exth th
  | v::rest ->
      let x,b = dest_exists(concl exth) in
      CHOOSE (v,exth) (mljf_chooses rest (ASSUME (vsubst [v,x] b)) th);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain_flat_saved_interface;;
type_invention_error := ml_rt_chain_flat_saved_tie;;
