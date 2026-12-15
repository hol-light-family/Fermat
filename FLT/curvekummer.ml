(* Pruned for this repository: 2 of the 19 theorems of this file are kept.   *)

needs "Library/galois.ml";;
needs "FLT/curvedegree.ml";;
needs "FLT/curvegaloiscover.ml";;
needs "FLT/curvetrace.ml";;

(* The unramified place of degree 1 over a simple root, for l' separable     *)
(* over l (internal)                                                         *)
let CURVE_PLACE_OVER_SIMPLE_ROOT_SEPARABLE = prove
 (`!k l l' (h:A->B) (j:B->C) v q x b.
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        separable_extension (l,l') j /\
        algebraic_extension (l,l') j /\ finite_extension (l,l') j /\
        curve_place (k,l) h v /\
        q IN ring_carrier(poly_ring (subring_generated l v) (:1)) /\
        monic (subring_generated l v) q /\
        x IN ring_carrier l' /\
        poly_extend (subring_generated l v,l') j (\u. x) q = ring_0 l' /\
        b IN v /\
        &0 < curve_ord l v
             (poly_extend (subring_generated l v,l) I (\u. b) q) /\
        ring_unit (subring_generated l v)
         (poly_extend (subring_generated l v,subring_generated l v) I (\u. b)
           (poly_deriv (subring_generated l v) q)) /\
        curve_ord l v (algebra_norm (l,l') j (ring_sub l' x (j b))) =
        curve_ord l v (poly_extend (subring_generated l v,l) I (\u. b) q)
        ==> ?w0. curve_place (k,l') (j o h) w0 /\
                 {y | y IN ring_carrier l /\ j y IN w0} = v /\
                 &0 < curve_ord l' w0 (ring_sub l' x (j b)) /\
                 ramification_index
                  (subring_generated l {y | y IN ring_carrier l /\ j y IN w0},
                   subring_generated l' w0) j
                  {y | y IN w0 /\
                       (y = ring_0 l' \/ ~(ring_inv l' y IN w0))} = 1 /\
                 residue_degree
                  (subring_generated l {y | y IN ring_carrier l /\ j y IN w0},
                   subring_generated l' w0) j
                  {y | y IN w0 /\
                       (y = ring_0 l' \/ ~(ring_inv l' y IN w0))} = 1 /\
                 !w. curve_place (k,l') (j o h) w /\
                     {y | y IN ring_carrier l /\ j y IN w} = v /\
                     &0 < curve_ord l' w (ring_sub l' x (j b))
                     ==> w = w0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l:B ring,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (l:B ring,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l:B ring,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `poly_extend (subring_generated l v,l) I (\u:1. b) (q:(1->num)->B) IN
    ring_carrier l`
  ASSUME_TAC THENL [REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~((j:B->C)(poly_extend (subring_generated l v,l) I (\u:1. b)
                (q:(1->num)->B)) = ring_0 l')`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`;
                   `poly_extend (subring_generated l v,l) I (\u:1. b)
                                (q:(1->num)->B)`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `&0 < curve_ord l v (poly_extend (subring_generated l v,l) I (\u:1. b)
                                      (q:(1->num)->B))` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) b IN ring_carrier l' /\
                ring_sub l' x ((j:B->C) b) IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ASM_SIMP_TAC[RING_SUB]];
    ALL_TAC] THEN
  SIMP_TAC[CURVE_FIBRE_SET_EQ_CONDITION; ASSUME `(v:B->bool) SUBSET
      ring_carrier l`] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> (!y. y IN v ==> j y IN w) /\ x IN w /\
            ring_sub l' x (j b) IN w`
  (LABEL_TAC "fibw") THENL
   [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    SUBGOAL_THEN `!y. y IN v ==> (j:B->C) y IN w` ASSUME_TAC THENL
     [UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN
      UNDISCH_TAC
       `!y. y IN ring_carrier l ==> ((j:B->C) y IN w <=> y IN v)` THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `x IN (w:C->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `v:B->bool`;
                     `w:C->bool`; `q:(1->num)->B`; `x:C`]
        CURVE_ROOT_IN_PLACE) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `ring_sub l' x ((j:B->C) b)`] CURVE_ORD_NORM)
                     THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`{w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
          !y. y IN ring_carrier l ==> (j y IN w <=> y IN v)}`;
    `\w. residue_degree (subring_generated l v,subring_generated l' w)
          (j:B->C) {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
    `\w. ramification_index (subring_generated l v,subring_generated l' w)
          (j:B->C) {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
    `\w. curve_ord l' w (ring_sub l' x ((j:B->C) b))`;
    `curve_ord l v (poly_extend (subring_generated l v,l) I (\u:1. b)
                                (q:(1->num)->B))`]
   ISUM_POSITIVE_UNIQUE_TERM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN
    X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    USE_THEN "fibw" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (CONJ
      (ASSUME `curve_place (k,l') ((j:B->C) o (h:A->B)) w`)
      (ASSUME `!y. y IN ring_carrier l ==> ((j:B->C) y IN w <=> y IN v)`))))
    THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                       `j:B->C`; `v:B->bool`; `w:C->bool`]
          CURVE_INERTIA_DEGREE_POS) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                       `j:B->C`; `v:B->bool`; `w:C->bool`]
          CURVE_RAMIFICATION_INDEX_POS) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                       `w:C->bool`; `ring_sub l' x ((j:B->C) b)`]
          CURVE_PLACE_ORD_NONNEG) THEN
        ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`;
                     `(j:B->C) o (h:A->B)`; `j:B->C`; `v:B->bool`;
                     `w:C->bool`; `q:(1->num)->B`; `x:C`; `b:B`]
        CURVE_SIMPLE_ROOT_ORD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                     `j:B->C`; `v:B->bool`; `w:C->bool`;
                     `poly_extend (subring_generated l v,l) I (\u:1. b)
                                  (q:(1->num)->B)`]
        CURVE_ORD_RESTRICT) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:C->bool` MP_TAC) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  EXISTS_TAC `w0:C->bool` THEN
  SUBGOAL_THEN `{y | y IN ring_carrier l /\ (j:B->C) y IN w0} = v`
  (fun th -> REWRITE_TAC[th]) THENL
   [SIMP_TAC[CURVE_FIBRE_SET_EQ_CONDITION; ASSUME `(v:B->bool) SUBSET
       ring_carrier l`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* n invertible in an algebraically closed k: the n-th roots of unity of l   *)
(* are the images of those of k, n of them                                   *)
let ALGEBRAICALLY_CLOSED_ROOTS_OF_UNITY_EXTENSION = prove
 (`!k l (h:A->B) n.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        ~(ring_of_num k n = ring_0 k)
        ==> {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l}
            HAS_SIZE n /\
            IMAGE h {x | x IN ring_carrier k /\ ring_pow k x n = ring_1 k} =
            {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_NUM_EQ_0]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_ROOTS_OF_UNITY_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[ring_monomorphism];
    MP_TAC(ISPECL [`k:A ring`; `n:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_SIMP_TAC[]]);;
