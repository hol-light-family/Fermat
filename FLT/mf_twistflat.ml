(* ========================================================================= *)
(* Helpers: TWF_CHOM, TWF_VSUM_HOM, TWF_SG_VSUM, TWF_FAMILY_TO_SET.          *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 10 theorems of this file are kept.   *)

needs "FLT/mf_group.ml";;
needs "Library/fieldtheory.ml";;
needs "Multivariate/complex_ring.ml";;

(* Basic facts of a ring homomorphism of the complex field. *)
let TWF_CHOM = prove
 (`!sg:complex->complex.
        ring_homomorphism(complex_ring,complex_ring) sg
        ==> sg(Cx(&0)) = Cx(&0) /\ sg(Cx(&1)) = Cx(&1) /\
            (!x y. sg(x + y) = sg x + sg y) /\
            (!x y. sg(x * y) = sg x * sg y)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN SIMP_TAC[]);;

(* A ring homomorphism of the complex field commutes with finite vsums. *)
let TWF_VSUM_HOM = prove
 (`!(sg:complex->complex) (g:A->complex) s.
        ring_homomorphism(complex_ring,complex_ring) sg /\ FINITE s
        ==> sg(vsum s g) = vsum s (\x. sg(g x))`,
  GEN_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[IMP_CONJ] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TWF_CHOM) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0]);;

(* sg on a finite combination with coefficients g f in K fixed by sg. *)
let TWF_SG_VSUM = prove
 (`!K (sg:complex->complex) (s:A->bool) c g.
        ring_homomorphism(complex_ring,complex_ring) sg /\
        (!x. x IN K ==> sg x = x) /\ FINITE s /\
        (!f. f IN s ==> g f IN K)
        ==> sg(vsum s (\f. c f * g f)) = vsum s (\f. sg(c f) * g f)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TWF_CHOM) THEN
  ASM_SIMP_TAC[TWF_VSUM_HOM] THEN MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]);;

(* An indexed family expansion as an expansion over the image set. *)
let TWF_FAMILY_TO_SET = prove
 (`!(t:A->bool) (c:A->complex) (e:A->complex->complex) (z:complex).
        FINITE t
        ==> vsum t (\i. c i * e i z) =
            vsum (IMAGE e t) (\w. vsum {i | i IN t /\ e i = w} c * w z)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `e:A->complex->complex`
    VSUM_IMAGE_GEN) o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `w:complex->complex` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_RESTRICT;
           ASSUME `FINITE(t:A->bool)`] THEN
  MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM]);;
