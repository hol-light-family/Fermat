(* ========================================================================= *)
(* INTEGRAL_EXTENSION_LYING_OVER, INTEGRAL_EXTENSION_INCOMPARABLE and        *)
(* INTEGRAL_EXTENSION_MAXIMAL_IDEAL of ANT/integral_primes.ml as they were   *)
(* stated before commit c5a0d88 of HOL Light, without integral_extension:    *)
(* see Library/hol_light_compat.ml.                                          *)
(* ========================================================================= *)

needs "Library/hol_light_compat.ml";;
needs "ANT/integral_primes.ml";;

let INTEGRAL_EXTENSION_LYING_OVER_OLD = prove
 (`!r s (f:A->B) p.
        ring_homomorphism(r,s) f /\
        (!y. y IN ring_carrier s ==> integral_element (r,s) f y) /\
        prime_ideal r p /\
        (!x. x IN ring_carrier r /\ f x = ring_0 s ==> x IN p)
        ==> ?q. prime_ideal s q /\ {x | x IN ring_carrier r /\ f x IN q} = p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_EXTENSION_LYING_OVER THEN
  ASM_REWRITE_TAC[integral_extension]);;

let INTEGRAL_EXTENSION_INCOMPARABLE_OLD = prove
 (`!r s (f:A->B) q q'.
        ring_homomorphism(r,s) f /\
        (!y. y IN ring_carrier s ==> integral_element (r,s) f y) /\
        prime_ideal s q /\ ring_ideal s q' /\ q SUBSET q' /\
        {x | x IN ring_carrier r /\ f x IN q'} =
        {x | x IN ring_carrier r /\ f x IN q}
        ==> q = q'`,
  MESON_TAC[INTEGRAL_EXTENSION_INCOMPARABLE; integral_extension]);;

let INTEGRAL_EXTENSION_MAXIMAL_IDEAL_OLD = prove
 (`!r s (f:A->B) q.
        ring_homomorphism(r,s) f /\
        (!y. y IN ring_carrier s ==> integral_element (r,s) f y) /\
        prime_ideal s q
        ==> (maximal_ideal s q <=>
             maximal_ideal r {x | x IN ring_carrier r /\ f x IN q})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_EXTENSION_MAXIMAL_IDEAL THEN
  ASM_REWRITE_TAC[integral_extension]);;
