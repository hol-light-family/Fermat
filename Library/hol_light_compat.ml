(* ========================================================================= *)
(* The statements of some theorems of HOL Light's library before commit      *)
(* c5a0d88 of HOL Light, which made them more general or stated them with    *)
(* rational_field and integral_extension. Each is proved here from the new   *)
(* theorem and bound to the name of the theorem with the suffix _OLD, so     *)
(* that the proofs written against the earlier statements are unchanged:     *)
(* they name the _OLD theorems.                                              *)
(*                                                                           *)
(* The new statements:                                                       *)
(*                                                                           *)
(*   GROUP_SUM_HOMOMORPHIC_IMAGE: no hypotheses abelian_group G and          *)
(*   abelian_group H;                                                        *)
(*   GROUP_SUM_RING_ADDITIVE_GROUP: no hypothesis FINITE s;                  *)
(*   RING_COPRIME_DIVPROD_LEFT and the like: UFD r \/ bezout_ring r for      *)
(*   UFD r \/ integral_domain r /\ bezout_ring r;                            *)
(*   IN_POLY_RING_CARRIER, POLY_MONOMIALS_FINITE, POWSER_MONOMIALS: the      *)
(*   polynomial p is bound by the quantifier;                                *)
(*   INTEGRAL_ELEMENT_TRANS, and INTEGRAL_EXTENSION_LYING_OVER and the like  *)
(*   (in ANT/integral_primes_compat.ml):                                     *)
(*   integral_extension (r,s) f for ring_homomorphism(r,s) f /\ !y. y IN     *)
(*   ring_carrier s ==> integral_element (r,s) f y;                          *)
(*   ISOMORPHIC_PRIME_SUBFIELD_RATIONAL_FIELD, NUMBER_FIELD_RATIONAL_FIELD:  *)
(*   rational_field for subfield_generated real_ring {}.                     *)
(*                                                                           *)
(* The definition of rational_field of Library/fieldtheory.ml is bound to    *)
(* RATIONAL_FIELD_EQ_PRIME_SUBFIELD here, before Library/rational_field.ml   *)
(* binds the name rational_field to another equation.                        *)
(* ========================================================================= *)

needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/numfield.ml";;

let RATIONAL_FIELD_EQ_PRIME_SUBFIELD = rational_field;;

let GROUP_SUM_HOMOMORPHIC_IMAGE_OLD = prove
 (`!G H (f:A->B) k (g:K->A).
        abelian_group G /\ abelian_group H /\ group_homomorphism(G,H) f /\
        FINITE {i | i IN k /\ ~(g i = group_id G)} /\
        (!i. i IN k ==> g i IN group_carrier G)
        ==> f(group_sum G k g) = group_sum H k (f o g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_SUM_HOMOMORPHIC_IMAGE THEN
  ASM_REWRITE_TAC[]);;

let GROUP_SUM_RING_ADDITIVE_GROUP_OLD = prove
 (`!r s (f:K->A).
        FINITE s ==> group_sum (ring_additive_group r) s f = ring_sum r s f`,
  SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP]);;

let RING_COPRIME_DIVPROD_LEFT_OLD = prove
 (`!r a b c:A.
        (UFD r \/ integral_domain r /\ bezout_ring r) /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_divides r c (ring_mul r a b) /\ ring_coprime r (a,c)
        ==> ring_divides r c b`,
  MESON_TAC[RING_COPRIME_DIVPROD_LEFT]);;

let RING_COPRIME_DIVPROD_RIGHT_OLD = prove
 (`!r a b c:A.
        (UFD r \/ integral_domain r /\ bezout_ring r) /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_divides r c (ring_mul r a b) /\ ring_coprime r (b,c)
        ==> ring_divides r c a`,
  MESON_TAC[RING_COPRIME_DIVPROD_RIGHT]);;

let RING_COPRIME_LMUL_OLD = prove
 (`!r a b c:A.
        (UFD r \/ integral_domain r /\ bezout_ring r) /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> (ring_coprime r (ring_mul r a b,c) <=>
             ring_coprime r (a,c) /\ ring_coprime r (b,c))`,
  MESON_TAC[RING_COPRIME_LMUL]);;

let RING_COPRIME_PRODUCT_OLD = prove
 (`!r (a:A) (f:K->A) s.
     (UFD r \/ integral_domain r /\ bezout_ring r) /\
     a IN ring_carrier r /\ FINITE s /\
     (!i. i IN s ==> ring_coprime r (a, f i))
     ==> ring_coprime r (a, ring_product r s f)`,
  MESON_TAC[RING_COPRIME_PRODUCT]);;

let RING_COPRIME_RPOW_OLD = prove
 (`!r a (b:A) n.
     (UFD r \/ integral_domain r /\ bezout_ring r) /\
     a IN ring_carrier r /\ b IN ring_carrier r /\
     ring_coprime r (a, b)
     ==> ring_coprime r (a, ring_pow r b n)`,
  MESON_TAC[RING_COPRIME_RPOW]);;

let RING_COPRIME_LPOW_OLD = prove
 (`!r a (b:A) n.
     (UFD r \/ integral_domain r /\ bezout_ring r) /\
     a IN ring_carrier r /\ b IN ring_carrier r /\
     ring_coprime r (a, b)
     ==> ring_coprime r (ring_pow r a n, b)`,
  MESON_TAC[RING_COPRIME_LPOW]);;

let RING_COPRIME_PRODUCT_DIVIDES_OLD = prove
 (`!r p (s:K->bool) x:A.
        (UFD r \/ integral_domain r /\ bezout_ring r) /\
        FINITE s /\
        x IN ring_carrier r /\
        (!i. i IN s ==> p i IN ring_carrier r) /\
        pairwise (\i j. ring_coprime r (p i,p j)) s
        ==> (ring_divides r (ring_product r s p) x <=>
             !i. i IN s ==> ring_divides r (p i) x)`,
  MESON_TAC[RING_COPRIME_PRODUCT_DIVIDES]);;

let IN_POLY_RING_CARRIER_OLD = prove
 (`!(r:A ring) (s:V->bool).
        p IN ring_carrier(poly_ring r s) <=>
        ring_polynomial r p /\ poly_vars r p SUBSET s`,
  REWRITE_TAC[IN_POLY_RING_CARRIER]);;

let POLY_MONOMIALS_FINITE_OLD = prove
 (`!(r:A ring) (s:V->bool).
        p IN ring_carrier(poly_ring r s)
        ==> FINITE {m | ~(p m = ring_0 r)}`,
  MESON_TAC[POLY_MONOMIALS_FINITE]);;

let POWSER_MONOMIALS_OLD = prove
 (`!(r:A ring) (s:V->bool) m.
        p IN ring_carrier(powser_ring r s) /\ ~(p m = ring_0 r)
        ==> monomial s m`,
  MESON_TAC[POWSER_MONOMIALS]);;

let ISOMORPHIC_PRIME_SUBFIELD_RATIONAL_FIELD_OLD = prove
 (`!k:A ring.
        field k
        ==> (subfield_generated k {} isomorphic_ring
             subfield_generated real_ring {} <=>
             ring_char k = 0)`,
  REWRITE_TAC[GSYM RATIONAL_FIELD_EQ_PRIME_SUBFIELD;
              ISOMORPHIC_PRIME_SUBFIELD_RATIONAL_FIELD]);;

let NUMBER_FIELD_RATIONAL_FIELD_OLD = prove
 (`number_field (subfield_generated real_ring {})`,
  REWRITE_TAC[GSYM RATIONAL_FIELD_EQ_PRIME_SUBFIELD;
              NUMBER_FIELD_RATIONAL_FIELD]);;

let INTEGRAL_ELEMENT_TRANS_OLD = prove
 (`!r:A ring s:B ring t:C ring f g x.
        ring_homomorphism(r,s) f /\ ring_homomorphism(s,t) g /\
        (!y. y IN ring_carrier s ==> integral_element (r,s) f y) /\
        integral_element (s,t) g x
        ==> integral_element (r,t) (g o f) x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_TRANS THEN
  EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[integral_extension]);;
