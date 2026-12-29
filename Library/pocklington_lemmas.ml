(* ========================================================================= *)
(* Lemmas on multiplicative orders and on powers modulo a prime beside       *)
(* Library/pocklington.ml.                                                   *)
(* ========================================================================= *)

needs "Library/pocklington.ml";;

let ORDER_EXP_DIVIDES_COFACTOR = prove
 (`!n a e f. order n a divides e * f ==> order n (a EXP f) divides e`,
  REWRITE_TAC[ORDER_EXP_DIVIDES]);;

