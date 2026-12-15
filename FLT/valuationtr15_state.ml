(* ========================================================================= *)
(* Load lines and parser settings (numeral priorities, the flag for invented *)
(* type variables, interface lines) and no definitions or theorems: the      *)
(* files that load this file are read in this parser state.                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/permutations.ml";;
needs "Library/galois.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/flatness.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/numfield.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/integrality.ml";;
needs "Library/ring_det.ml";;
needs "ANT/relative_split.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/ideal_arith.ml";;
needs "Algebra/integral.ml";;
needs "Library/fieldtheory.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/primes.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/integral.ml";;
needs "Library/symmetric_group.ml";;
type_invention_error := true;;
needs "FLT/valuation_finite.ml";;
needs "FLT/valuationext.ml";;
needs "FLT/curveplace.ml";;
needs "FLT/integralfinite.ml";;
needs "FLT/valuationtr14.ml";;
