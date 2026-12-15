(* Pruned for this repository: none of the 47 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "Multivariate/cauchy.ml";;

parse_as_infix("pi_holomorphic_on",(12,"right"));;

(* A library file defines a constant eta.                                    *)
let complexaux_eta_hidden = is_hidden "eta";;
hide_constant "eta";;
if not complexaux_eta_hidden then unhide_constant "eta";;
