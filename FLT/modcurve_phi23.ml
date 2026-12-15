(* Pruned for this repository: none of the 2 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "Library/ringtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* Phi_2.                                                                    *)
(* ------------------------------------------------------------------------- *)

let PHI_TWO_C2 = new_definition
 `phi_two_c2 =
    let r = poly_ring integer_ring (:1) and x = poly_var integer_ring one in
    ring_sub r (ring_add r (ring_neg r (ring_pow r x 2)) (ring_mul r
      (ring_of_int r (&1488)) x)) (ring_of_int r (&162000))`;;

let PHI_TWO_C1 = new_definition
 `phi_two_c1 =
    let r = poly_ring integer_ring (:1) and x = poly_var integer_ring one in
    ring_add r (ring_add r (ring_mul r (ring_of_int r (&1488)) (ring_pow r x
      2)) (ring_mul r (ring_of_int r (&40773375)) x)) (ring_of_int r
      (&8748000000))`;;

let PHI_TWO_C0 = new_definition
 `phi_two_c0 =
    let r = poly_ring integer_ring (:1) and x = poly_var integer_ring one in
    ring_sub r (ring_add r (ring_sub r (ring_pow r x 3) (ring_mul r
      (ring_of_int r (&162000)) (ring_pow r x 2))) (ring_mul r (ring_of_int
      r (&8748000000)) x)) (ring_of_int r (&157464000000000))`;;

let PHI_TWO = new_definition
 `phi_two =
    let r = poly_ring (poly_ring integer_ring (:1)) (:1) and c = poly_const
      (poly_ring integer_ring (:1)) and y = poly_var (poly_ring
      integer_ring (:1)) one in
    ring_add r (ring_add r (ring_add r (ring_pow r y 3) (ring_mul r (c
      phi_two_c2) (ring_pow r y 2))) (ring_mul r (c phi_two_c1) y)) (c
      phi_two_c0)`;;
