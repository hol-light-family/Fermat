(* Pruned for this repository: none of the 2 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

let mg_x0model_cover_saved_tie = !type_invention_error;;
(* The needs lines. The covering vocabulary comes first: its files of        *)
(* glued curves use the name places as a variable and must be read before    *)
(* ANT/number_field_places.ml, which the files of the model bring.           *)
type_invention_error := false;;
needs "FLT/mg_cover_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_end.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cusps.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_attach.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_fullcharts.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
let mg_x0model_cover_saved_tie_1 = !type_invention_error;;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := mg_x0model_cover_saved_tie_1;;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_x0model_heightone_gauss.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_crossing_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_x0ss_cards.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_ssplaces.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_equation.ml";;
(* The homes of the theorems of the tree that the proofs cite, each file     *)
(* read under the numeral priorities of its own fresh load.                  *)
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvegoodred.ml";;
type_invention_error := false;;
needs "FLT/curvebcdivisible.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "100/green.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvefinitefield.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curveconstlspace.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curveconstfibre.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curveconstgenus.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curveconstdescent.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/curvepathintegral.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvefrobfixed.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvefrobendo.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/curvefrobdivisor.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvepic0finite.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ssuniformiser.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobssplaces.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/curveannulusabv.ml";;
type_invention_error := false;;
needs "FLT/ssplacesfinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := true;;

let mg_x0model_cover_saved_interface = !the_interface;;
prioritize_num();;

(* Instantiation by the names of the variables of the goal: an argument is   *)
(* a variable of the goal or of its assumptions, given by its name, a        *)
(* constant applied to such arguments, or a term given as it is.             *)

type mg_x8_arg = Xv of string | Xf of string * mg_x8_arg list | Xt of term;;

let mg_x8_term ((asl,w):goal) =
  let fvs = freesl (w::map (concl o snd) asl) in
  let var s = try find (fun x -> fst(dest_var x) = s) fvs
              with Failure _ -> failwith("mg_x8_term: no variable " ^ s) in
  let rec tm a =
    match a with
      Xv s -> var s
    | Xf(c,l) -> list_mk_icomb c (map tm l)
    | Xt t -> t in
  tm;;

let (MG_X8_SPECL_TAC:mg_x8_arg list -> thm -> tactic) =
  fun l th gl -> MP_TAC(ISPECL (map (mg_x8_term gl) l) th) gl;;

the_interface := mg_x0model_cover_saved_interface;;
type_invention_error := mg_x0model_cover_saved_tie;;
