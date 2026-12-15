(* ========================================================================= *)
(* Load lines and parser settings (numeral priorities, the flag for invented *)
(* type variables, interface lines) and no definitions or theorems: the      *)
(* files that load this file are read in this parser state.                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/dedekind_valuation.ml";;
type_invention_error := true;;
