(* Pruned for this repository: the one theorem of this file is not kept;     *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/cohlevel.ml";;
needs "FLT/cohcarrier.ml";;
needs "FLT/cohtransferhecke.ml";;

(* ------------------------------------------------------------------------- *)
(* Conjugation map.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The conjugation map of the Hecke correspondence at l on Gamma_H(N) INTER  *)
(* Gamma^0(l), with values in the whole of Gamma_H(N).                       *)
let hcoh_c_top = new_definition
 `hcoh_c_top (l:num) (m:int^2^2) = cohcarrier_conj_upper l m`;;

