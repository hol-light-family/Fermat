(* ========================================================================= *)
(* Lemmas on automorphisms, local rings, rings of fractions, power series    *)
(* and sums over orbits in rings beside Library/ringtheory.ml.               *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;

let RING_HOMOMORPHISM_PRODUCT_RING_RESTRICTION_ALT = prove
 (`!(w:W ring) (X:V->bool) Y.
        Y SUBSET X
        ==> ring_homomorphism(product_ring X (\x. w),product_ring Y (\x. w))
                             (RESTRICTION Y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `y:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN EXISTS_TAC `\f:V->W. f y` THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL [`\x:V. (w:W ring)`; `X:V->bool`; `y:V`]
    RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[]]);;

let POWSER_MUL_VARS = prove
 (`!(r:A ring) (i:V) j.
        poly_mul r (poly_var r i) (poly_var r j) =
        \m. if m = monomial_mul (monomial_var i) (monomial_var j)
            then ring_1 r else ring_0 r`,
  REPEAT GEN_TAC THEN SIMP_TAC[POWSER_VAR_MUL; RING_POWERSERIES_VAR] THEN
  REWRITE_TAC[poly_var] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `m:V->num` THEN BETA_TAC THEN
  MP_TAC(MONOMIAL_RULE
   `!m1 m2 m:V->num. monomial_mul m1 m2 = m <=>
                     monomial_divides m1 m /\ monomial_div m m1 = m2`) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`monomial_var (i:V)`; `monomial_var (j:V)`; `m:V->num`]) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [EQ_SYM_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let LOCALIZATION_MAP_I_FRACTIONATE = prove
 (`!(r0:A ring) r s c.
        ring_homomorphism(r0,r) I /\ ring_multsys r0 s /\ ring_multsys r s /\
        c IN ring_carrier r0
        ==> localization_map (r0,r) I s s (ring_fractionate r0 s c) =
            ring_fractionate r s c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_fractionate] THEN BETA_TAC THEN
  MP_TAC(ISPECL [`r0:A ring`; `r:A ring`; `I:A->A`; `s:A->bool`; `s:A->bool`;
                 `c:A`; `ring_1 r0:A`] LOCALIZATION_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_I; SUBSET_REFL] THEN ASM_MESON_TAC[ring_multsys];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r0:A ring`; `r:A ring`; `I:A->A`] RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let POLY_RING_POW_POWSER_UNIV = prove
 (`!(r:A ring) (s:V->bool) (x:(V->num)->A) (n:num).
        ring_pow (poly_ring r s) x n = ring_pow (powser_ring r (:V)) x n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_pow; POLY_RING; POWSER_RING]);;

