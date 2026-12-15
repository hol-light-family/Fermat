(* Pruned for this repository: none of the 7 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/heckeinst.ml";;

(* ------------------------------------------------------------------------- *)
(* cohcarrier_is_eis: T_l0 F = (l0 + 1) F.                                   *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_is_eis = new_definition
 `cohcarrier_is_eis (r:R ring) M (H:int->bool) (A:B group#(R->B->B)) l0 f <=>
        cohcarrier_hecke_t M H l0 A f =
        SND(cohcarrier_h1 M H A) (ring_of_num r (l0 + 1)) f`;;
