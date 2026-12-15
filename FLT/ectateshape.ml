(* Pruned for this repository: none of the 19 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)
needs "Elliptic/elliptic_base.ml";;

needs "FLT/ectateh11.ml";;
needs "Elliptic/eclocalglobal.ml";;
let ectateshape_tie = !type_invention_error;;
let ectateshape_hide =
  filter (fun c -> can get_const_type c && not(is_hidden c))
         ["V"; "Z"; "PI"; "FV"];;
type_invention_error := false;;
do_list hide_constant ectateshape_hide;;
needs "FLT/localfield_kummer.ml";;
do_list unhide_constant ectateshape_hide;;
type_invention_error := ectateshape_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ectateshape_iface = !the_interface;;
let ellport_ectateshape_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ectateshape_iface;;
type_invention_error := ellport_ectateshape_tie;;
