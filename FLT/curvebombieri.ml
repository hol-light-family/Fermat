(* Pruned for this repository: 1 of the 29 theorems of this file is kept.    *)

needs "FLT/curveplace.ml";;
needs "FLT/curvelspace.ml";;
needs "FLT/curvedegree.ml";;
needs "FLT/curveconstgenus.ml";;
needs "FLT/curveconstdiff.ml";;
needs "FLT/curveconstfieldext.ml";;
needs "FLT/curvefrobendo.ml";;
needs "Library/fieldtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* The q-power Frobenius endomorphism fr and places: restriction along fr    *)
(* has ramification index q.                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_ENDO_RAMIFICATION_INDEX =
  let c5_ram_core = prove
   (`!k l (h:A->B) fr q w.
          field_extension (k,l) h /\ ring_homomorphism (l,l) fr /\
          (!c. c IN ring_carrier k ==> fr (h c) = h c) /\
          (!x. x IN ring_carrier l
               ==> ?y. y IN ring_carrier l /\ fr y = ring_pow l x q) /\
          (!y. y IN ring_carrier l
               ==> ?x. x IN ring_carrier l /\ fr y = ring_pow l x q) /\
          ~(q = 0) /\ curve_place (k,l) h w /\
          (?u. u IN ring_carrier l /\ ~(u = ring_0 l) /\ curve_ord l w u = &1)
          ==> ramification_index
               (subring_generated l {x | x IN ring_carrier l /\ fr x IN w},
                subring_generated l w) fr
               {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} = q`,
    let ar1 = prove
     (`!e q z. &e:int = &q * z /\ 0 < e ==> q <= e`,
      REPEAT GEN_TAC THEN
      DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
       (SPEC `z:int` INT_IMAGE) THEN
      REWRITE_TAC[INT_MUL_RNEG; INT_OF_NUM_MUL; INT_OF_NUM_EQ] THENL
       [STRIP_TAC THEN UNDISCH_TAC `0 < e` THEN
        ASM_REWRITE_TAC[LT_NZ; MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
        GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `q = q * 1`] THEN
        REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
        STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP
         (INT_ARITH `!e m. &e:int = -- &m ==> &e:int = &0`)) THEN
        REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `e = ramification_index
           (subring_generated l {x | x IN ring_carrier l /\ (fr:B->B) x IN w},
            subring_generated l w) fr
           {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    SUBGOAL_THEN `field (k:A ring) /\ ring_homomorphism (k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_monomorphism (l,l) (fr:B->B)` ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (l,l) (fr:B->B)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `(fr:B->B) (ring_0 l) = ring_0 l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; ring_homomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (k,l) (h:A->B) {x | x IN ring_carrier l /\ (fr:B->B) x IN w}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k:A ring`; `l:B ring`;
                     `h:A->B`; `h:A->B`; `fr:B->B`; `w:B->bool`]
       CURVE_PLACE_RESTRICT_NE) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `?z:B. z IN ring_carrier l /\ ~(z IN w)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ASSUME `(w:B->bool) SUBSET ring_carrier l`) THEN
        UNDISCH_TAC `~(w:B->bool = ring_carrier l)` THEN SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `?y:B. y IN ring_carrier l /\ fr y = ring_pow l z q`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z:B`;
                     `q:num`] CURVE_PLACE_POW_IN) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_place (k,l) ((fr:B->B) o (h:A->B)) w` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k:A ring`; `l:B ring`;
                     `(fr:B->B) o (h:A->B)`; `h:A->B`; `I:B->B`; `w:B->bool`]
       CURVE_PLACE_RESTRICT_NE) THEN
      REWRITE_TAC[I_THM; o_THM; RING_HOMOMORPHISM_I] THEN
      SUBGOAL_THEN `{x | x IN ring_carrier l /\ x IN w} = (w:B->bool)`
      SUBST1_TAC THENL
       [MP_TAC(ASSUME `(w:B->bool) SUBSET ring_carrier l`) THEN SET_TAC[];
        ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[field_extension] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier l
          ==> ((fr:B->B) y IN w <=> y IN
            {x | x IN ring_carrier l /\ fr x IN w})`
    ASSUME_TAC THENL [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `fr:B->B`;
                   `{x | x IN ring_carrier l /\ (fr:B->B) x IN w}`; `w:B->bool`]
     CURVE_RAMIFICATION_INDEX_POS) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `fr:B->B`;
                   `{x | x IN ring_carrier l /\ (fr:B->B) x IN w}`; `w:B->bool`]
     CURVE_RAMIFICATION_INDEX_ORD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC)
      (LABEL_TAC "min")) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(e:num) <= q` ASSUME_TAC THENL
     [SUBGOAL_THEN `?x1:B. x1 IN ring_carrier l /\ fr x1 = ring_pow l u q`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(x1:B = ring_0 l)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `(fr:B->B) x1 = ring_pow l u q` THEN
        ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
        ASM_SIMP_TAC[FIELD_POW_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`;
                     `q:num`] CURVE_ORD_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `&e <= curve_ord l w ((fr:B->B) x1)` MP_TAC THENL
       [USE_THEN "min" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_LT; LT_NZ];
        ASM_REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_LE]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?y:B. y IN ring_carrier l /\ (fr:B->B) t = ring_pow l y q`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(y:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `(fr:B->B) t = ring_pow l y q` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> concl th = `(fr:B->B) (ring_0 l) = ring_0 l`)) THEN
      ASM_SMT_TAC[ring_monomorphism; RING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`;
                   `q:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `curve_ord l w ((fr:B->B) t) = &e` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(q:num) <= e` MP_TAC THENL
     [MATCH_MP_TAC ar1 THEN EXISTS_TAC `curve_ord l w (y:B)` THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `(e:num) <= q` THEN ARITH_TAC]) in
  prove
   (`!k l (h:A->B) fr q w.
          field_extension (k,l) h /\ ring_homomorphism (l,l) fr /\
          (!c. c IN ring_carrier k ==> fr (h c) = h c) /\
          (!x. x IN ring_carrier l
               ==> ?y. y IN ring_carrier l /\ fr y = ring_pow l x q) /\
          (!y. y IN ring_carrier l
               ==> ?x. x IN ring_carrier l /\ fr y = ring_pow l x q) /\
          ~(q = 0) /\ curve_place (k,l) h w
          ==> ramification_index
               (subring_generated l {x | x IN ring_carrier l /\ fr x IN w},
                subring_generated l w) fr
               {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} = q`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `fr:B->B`; `q:num`;
                   `w:B->bool`] c5_ram_core) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_ORD_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:B` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_0 l:B`; `2`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ; RING_0] THEN
    INT_ARITH_TAC);;
