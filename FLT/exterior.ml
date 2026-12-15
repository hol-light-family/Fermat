(* Pruned for this repository: 1 of the 53 theorems of this file is kept.    *)

needs "Library/tensor.ml";;
needs "Library/ring_det.ml";;
needs "Library/linear_algebra.ml";;
needs "Algebra/localization.ml";;

(* ------------------------------------------------------------------------- *)
(* Section 4. Localization at the powers of g. The universal property of r_s *)
(* up to isomorphism, keeping the map.                                       *)
(* ------------------------------------------------------------------------- *)

let RING_LOCALIZATION_UNIVERSAL_ISOMORPHISM = prove
 (`!r:A ring s (r':B ring) alpha.
        ring_multsys r s /\
        ring_homomorphism (r,r') alpha /\
        (!x. x IN s ==> ring_unit r' (alpha x)) /\
        (!y. y IN ring_carrier r'
             ==> ?a b. a IN ring_carrier r /\ b IN s /\
                       ring_mul r' y (alpha b) = alpha a) /\
        (!x. x IN ring_carrier r
             ==> (alpha x = ring_0 r' <=>
                  ?c. c IN s /\ ring_mul r c x = ring_0 r))
        ==> ?g. ring_isomorphism(ring_localization r s,r') g /\
                !x. x IN ring_carrier r
                    ==> g(ring_fractionate r s x) = alpha x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM RING_MONOMORPHISM_EPIMORPHISM] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `r':B ring`; `alpha:A->B`]
                RING_LOCALIZATION_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(A#A->bool)->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:(A#A->bool)->B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!b:A. b IN s ==> b IN ring_carrier r` (LABEL_TAC "scar") THENL
  [ASM_MESON_TAC[RING_MULTSYS_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier r /\ b IN s
          ==> ring_mul r' (g (ring_localequiv r s (a,b))) (alpha b) =
              (alpha:A->B) a`
   (LABEL_TAC "germ") THENL
  [REPEAT STRIP_TAC THEN
   MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `a:A`; `b:A`]
     LOCALEQUIV_MUL_LCANCEL) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(MP_TAC o AP_TERM `g:(A#A->bool)->B`) THEN MP_TAC(ISPECL
    [`ring_localization r s:(A#A->bool)ring`; `r':B ring`; `g:(A#A->bool)->B`]
    RING_HOMOMORPHISM_MUL) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(MP_TAC o SPECL
    [`ring_localequiv r s (a:A,b)`; `ring_fractionate r s (b:A)`]) THEN
   ANTS_TAC THENL
   [CONJ_TAC THENL
    [MATCH_MP_TAC RING_LOCALEQUIV_IN_CARRIER THEN ASM_SIMP_TAC[];
     MATCH_MP_TAC RING_FRACTIONATE_IN_CARRIER THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
   DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
  [ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
   X_GEN_TAC `z:A#A->bool` THEN STRIP_TAC THEN
   SUBGOAL_THEN `?a:A b:A. a IN ring_carrier r /\ b IN s /\
                           z = ring_localequiv r s (a,b)`
   STRIP_ASSUME_TAC THENL
    [UNDISCH_TAC `(z:A#A->bool) IN ring_carrier (ring_localization r s)` THEN
     ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER; IN_ELIM_THM] THEN MESON_TAC[];
     ALL_TAC] THEN
   SUBGOAL_THEN `(alpha:A->B) a = ring_0 r'` ASSUME_TAC THENL
   [USE_THEN "germ" (MP_TAC o SPECL [`a:A`; `b:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBST1_TAC(SYM(ASSUME `z = ring_localequiv r s (a:A,b)`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN MP_TAC(ISPECL
    [`r:A ring`; `s:A->bool`; `a:A`; `b:A`] RING_LOCALEQUIV_EQ_0_GEN) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `a:A` o check(fun th ->
      is_forall(concl th) && free_in `ring_0 r:A` (concl th))) THEN
   ASM_REWRITE_TAC[];
   REWRITE_TAC[ring_epimorphism] THEN ASM_REWRITE_TAC[] THEN
   REWRITE_TAC[ring_image; EXTENSION; IN_IMAGE] THEN
   X_GEN_TAC `y:B` THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_localequiv r s (a:A,b)` THEN
    SUBGOAL_THEN
     `ring_localequiv r s (a:A,b) IN ring_carrier (ring_localization r s)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_LOCALEQUIV_IN_CARRIER THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul (r':B ring) y (alpha b) =
                  ring_mul r' (g (ring_localequiv r s (a:A,b))) (alpha b)`
    ASSUME_TAC THENL
     [USE_THEN "germ" (MP_TAC o SPECL [`a:A`; `b:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (r':B ring) (alpha (b:A))` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_unit] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `g (ring_localequiv r s (a:A,b)) IN ring_carrier (r':B ring)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
      `ring_mul (r':B ring) y (ring_mul r' (alpha (b:A)) (x:B))` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_MUL_RID]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul (r':B ring) (g (ring_localequiv r s (a:A,b)))
                           (ring_mul r' (alpha b) (x:B))` THEN
    CONJ_TAC THENL
    [SUBGOAL_THEN
       `ring_mul (r':B ring) y (ring_mul r' (alpha (b:A)) (x:B)) =
        ring_mul r' (ring_mul r' y (alpha b)) x /\
        ring_mul (r':B ring) (g (ring_localequiv r s (a:A,b)))
                             (ring_mul r' (alpha b) (x:B)) =
        ring_mul r' (ring_mul r' (g (ring_localequiv r s (a,b))) (alpha b)) x`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
      [CONJ_TAC THEN MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     ASM_REWRITE_TAC[] THEN
     USE_THEN "germ" (MP_TAC o SPECL [`a:A`; `b:A`]) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     DISCH_THEN SUBST1_TAC THEN REFL_TAC;
     ASM_SMT_TAC[RING_MUL_RID]]]]);;
