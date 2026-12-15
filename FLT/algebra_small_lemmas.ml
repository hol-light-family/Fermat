(* ========================================================================= *)
(* Small lemmas of general use on rings.                                     *)
(*                                                                           *)
(*   RING_OF_INT_POLY_RING  the integers of a polynomial ring.               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

let algebra_small_lemmas_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/vectorspaces.ml";;
type_invention_error := false;;
needs "Algebra/algebras.ml";;
type_invention_error := false;;
needs "ANT/ideal_arith.ml";;
type_invention_error := true;;

let algebra_small_lemmas_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The integers of a polynomial ring are the constant polynomials at the     *)
(* integers of the base ring.                                                *)
(* ------------------------------------------------------------------------- *)

let RING_OF_INT_POLY_RING = prove
 (`!(r:A ring) (s:V->bool) n.
        ring_of_int (poly_ring r s) n = poly_const r (ring_of_int r n)`,
  MESON_TAC[RING_HOMOMORPHISM_RING_OF_INT; RING_HOMOMORPHISM_POLY_CONST]);;

the_interface := algebra_small_lemmas_saved_interface;;
type_invention_error := algebra_small_lemmas_saved_tie;;
