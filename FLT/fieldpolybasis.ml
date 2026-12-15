(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

needs "Library/fieldtheory.ml";;

(* Multiplication by a nonzero v maps an independent set to an independent   *)
(* set                                                                       *)
let RING_INDEPENDENT_IMAGE_RING_MUL = prove
 (`!k l (h:A->B) s v.
        integral_domain l /\ ring_homomorphism (k,l) h /\
        v IN ring_carrier l /\ ~(v = ring_0 l) /\
        ring_independent (k,l) h s
        ==> ring_independent (k,l) h (IMAGE (ring_mul l v) s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_INDEPENDENT_IMP_SUBSET) THEN
  SUBGOAL_THEN `IMAGE (ring_mul l v) s SUBSET ring_carrier (l:B ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[RING_MUL; SUBSET];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_independent (k,l) (h:A->B) s` THEN
  ASM_REWRITE_TAC[ring_independent; ring_dependent] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; CONTRAPOS_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x y. x IN s /\ y IN s /\ ring_mul l v x = ring_mul l v y
          ==> (x:B) = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `v:B`] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_mul l v) s DELETE ring_mul l v a =
    IMAGE (ring_mul l (v:B)) (s DELETE a)`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ a IN s
      ==> IMAGE f s DELETE f a = IMAGE (f:B->B) (s DELETE a)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s DELETE (a:B)`; `v:B`]
    RING_SPAN_IMAGE_MUL) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:B) = b`
   (fun th -> SUBST_ALL_TAC th THEN ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `v:B`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SUBSET; RING_SPAN_SUBSET]);;
