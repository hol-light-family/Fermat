(* Pruned for this repository: 1 of the 28 theorems of this file is kept.    *)

needs "FLT/matrixdeformations.ml";;
needs "FLT/schlessinger.ml";;

(* ------------------------------------------------------------------------- *)
(* The completion for a decreasing chain of ideals. filtered_completion_ring *)
(* r J is the subring of product_ring (:num) (\n. quotient_ring r (J n)) of  *)
(* the sequences of cosets with x(SUC n) SUBSET x n. The canonical map       *)
(* filtered_completion_ring_map r J sends a to its cosets a + J n.           *)
(* ------------------------------------------------------------------------- *)

let filtered_completion_ring = new_definition
 `filtered_completion_ring r (J:num->A->bool) =
        subring_generated
         (product_ring (:num) (\n. quotient_ring r (J n)))
         {x | !n. x n IN ring_carrier(quotient_ring r (J n)) /\
                  x (SUC n) SUBSET x n}`;;

let filtered_completion_ring_map = new_definition
 `filtered_completion_ring_map r (J:num->A->bool) a =
        \n. ring_coset r (J n) a`;;

let RESIDUE_MAP_IMP_RING_HOMOMORPHISM = prove
 (`!r k (p:A->K). residue_map (r,k) p ==> ring_homomorphism (r,k) p`,
  SIMP_TAC[residue_map; ring_epimorphism]);;

needs "FLT/contmazur.ml";;
