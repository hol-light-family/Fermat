(* Pruned for this repository: none of 133 theorems of this file is kept;    *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "Multivariate/metric.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/algebras.ml";;

(* ------------------------------------------------------------------------- *)
(* Weierstrass curves. weierstrass_form R (a1,a2,a3,a4,a6) (X,Y,Z) is the    *)
(* cubic Y^2 Z + a1 X Y Z + a3 Y Z^2 - X^3 - a2 X^2 Z - a4 X Z^2 - a6 Z^3 in *)
(* any ring.                                                                 *)
(* ------------------------------------------------------------------------- *)

let weierstrass_form = new_definition
 `weierstrass_form (R:B ring) (a1,a2,a3,a4,a6) (X,Y,Z) =
        ring_sub R
         (ring_add R (ring_mul R (ring_pow R Y 2) Z)
          (ring_add R (ring_mul R a1 (ring_mul R X (ring_mul R Y Z)))
           (ring_mul R a3 (ring_mul R Y (ring_pow R Z 2)))))
         (ring_add R (ring_pow R X 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X 2) Z))
           (ring_add R (ring_mul R a4 (ring_mul R X (ring_pow R Z 2)))
            (ring_mul R a6 (ring_pow R Z 3)))))`;;
