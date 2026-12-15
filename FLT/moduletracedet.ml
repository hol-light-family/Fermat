(* Pruned for this repository: 5 of the 49 theorems of this file are kept.   *)

needs "Library/linear_algebra.ml";;
needs "Algebra/flatness.ml";;

let MODULE_CHARPOLY_DIM_2 = prove
 (`!r (M:B group#(A->B->B)) f b.
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b /\ CARD b = 2
        ==> module_charpoly r M f =
            poly_add r
             (poly_sub r (poly_pow r (poly_var r one) 2)
                (poly_mul r (poly_const r (module_trace r M f))
                   (poly_var r one)))
             (poly_const r (module_det r M f))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_basis]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`]
    MODULE_ENDOMORPHISM_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`;
                 `a:B->B->A`] MODULE_CHARPOLY_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`;
                 `a:B->B->A`] MODULE_DET_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`;
                 `a:B->B->A`] MODULE_TRACE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(b:B->bool = {})` ASSUME_TAC THENL
   [ASM_MESON_TAC[CARD_CLAUSES; ARITH_RULE `~(0 = 2)`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff 0 (ring_charpoly r b (a:B->B->A)) = ring_det r b a /\
    coeff 1 (ring_charpoly r b a) = ring_neg r (ring_sum r b (\i. a i i)) /\
    coeff 2 (ring_charpoly r b a) = ring_1 r /\
    !d. 2 < d ==> coeff d (ring_charpoly r b a) = ring_0 r`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`]
      RING_CHARPOLY_COEFF_TRACE) THEN
    MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`]
      RING_CHARPOLY_COEFF_0) THEN
    MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`]
      RING_CHARPOLY_DEG_COEFF) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[RING_DET; RING_RULE
       `ring_mul r (ring_pow r (ring_neg r (ring_1 r)) 2) (x:A) = x`];
      MATCH_MP_TAC COEFF_ABOVE_DEG THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`]
          RING_CHARPOLY) THEN
        SIMP_TAC[POLY_RING; IN_ELIM_THM];
        ASM_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
  ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_SUB; COEFF_POLY_VARPOW;
               COEFF_POLY_MUL_VAR; RING_POWERSERIES_CONST; RING_SUM;
               COEFF_POLY_CONST] THEN
  SUBGOAL_THEN `d = 0 \/ d = 1 \/ d = 2 \/ 2 < d` STRIP_ASSUME_TAC THENL
   [ARITH_TAC;
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_SIMP_TAC[ARITH_RULE `2 < d ==> ~(d = 2) /\ ~(d = 0) /\ ~(d - 1 = 0)`]]
      THEN
  ASM_SIMP_TAC[RING_SUB_LZERO; RING_SUB_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
               RING_NEG_0; RING_0; RING_1; RING_DET; RING_SUM; RING_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Quadratic relations of an endomorphism in dimension 2.                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_CAYLEY_HAMILTON_DIM_2 = prove
 (`!r (M:B group#(A->B->B)) f b.
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b /\ CARD b = 2
        ==> !x. x IN group_carrier(FST M)
                ==> group_mul (FST M) (SND M (module_det r M f) x)
                     (group_mul (FST M)
                        (SND M (ring_neg r (module_trace r M f)) (f x))
                        (f(f x))) = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`] THEN
  STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_trace r (G:B group,e:A->B->B) f IN ring_carrier r /\
    module_det r (G,e) f IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[MODULE_TRACE]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_basis]) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`;
                   `b:B->bool`] MODULE_ENDOMORPHISM_MATRIX_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`;
                   `b:B->bool`; `a:B->B->A`] MODULE_DET_BASIS) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff 0 (module_charpoly r (G:B group,e:A->B->B) f) =
    module_det r (G,e) f /\
    coeff 1 (module_charpoly r (G,e) f) = ring_neg r (module_trace r (G,e) f) /\
    coeff 2 (module_charpoly r (G,e) f) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`;
                   `b:B->bool`] MODULE_CHARPOLY_DIM_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_SUB; COEFF_POLY_VARPOW;
                 COEFF_POLY_MUL_VAR; RING_POWERSERIES_CONST;
                  COEFF_POLY_CONST] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[RING_SUB_LZERO; RING_SUB_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
                 RING_NEG_0; RING_0; RING_1; RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN group_carrier G ==> (f:B->B) y IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism r ((G:B group,e:A->B->B),(G,e)) f` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ITER 0 f x = x /\ ITER 1 f x = (f:B->B) x /\ ITER 2 f x = f(f x)`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[TWO; ONE; ITER]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(G:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`]
    MODULE_CHARPOLY_CAYLEY_HAMILTON) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!X:num->B. X 0 IN group_carrier G /\ X 1 IN group_carrier G /\
               X 2 IN group_carrier G
               ==> group_sum G (0..2) X =
                   group_mul G (X 0) (group_mul G (X 1) (X 2))`
   (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o lhand o snd))
  THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[NUMSEG_CONV `0..2`] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; FINITE_INSERT;
                 FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
    ASM_REWRITE_TAC[CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS)] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[MODULE_SMUL; RING_NEG; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(e:A->B->B) (ring_1 r) (f(f x)) = f(f x)` SUBST1_TAC THENL
   [ASM_SMT_TAC[MODULE_1_SMUL]; REWRITE_TAC[]]);;

let MODULE_TRACE_DET_QUADRATIC_DIM_2 =
  let lemma1 = prove
 (`!G a b c d z:B.
        a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G /\
        d IN group_carrier G /\ z IN group_carrier G /\
        group_mul G (group_div G z b) d = group_id G /\
        group_mul G (group_mul G c z) (group_inv G a) = group_id G
        ==> group_div G a b = group_div G c d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `a:B`; `c:B`; `z:B`] (GROUP_RULE
   `!G a c z:B.
        a IN group_carrier G /\ c IN group_carrier G /\ z IN group_carrier G
        ==> (group_mul G (group_mul G c z) (group_inv G a) = group_id G <=>
             c = group_mul G a (group_inv G z))`)) THEN
  MP_TAC(ISPECL [`G:B group`; `b:B`; `d:B`; `z:B`] (GROUP_RULE
   `!G b d z:B.
        b IN group_carrier G /\ d IN group_carrier G /\ z IN group_carrier G
        ==> (group_mul G (group_div G z b) d = group_id G <=>
             d = group_mul G b (group_inv G z))`)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC(GROUP_RULE
   `!G a b z:B.
        a IN group_carrier G /\ b IN group_carrier G /\ z IN group_carrier G
        ==> group_div G a b =
            group_div G (group_mul G a (group_inv G z))
                        (group_mul G b (group_inv G z))`) THEN
  ASM_REWRITE_TAC[]) in
  let lemma2 = prove
 (`!G a b c d z:B.
        abelian_group G /\
        a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G /\
        d IN group_carrier G /\ z IN group_carrier G /\
        group_mul G (group_div G z b) d = group_id G /\
        group_mul G c (group_mul G (group_inv G a) z) = group_id G
        ==> group_div G a b = group_div G c d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC lemma1 THEN
  EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `group_mul (G:B group) c (group_mul G (group_inv G a) z) = group_id G` THEN
  SUBGOAL_THEN
    `group_mul G (group_inv G a) z = group_mul G z (group_inv G (a:B))`
  SUBST1_TAC THENL [ASM_MESON_TAC[abelian_group; GROUP_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]) in
  prove
 (`!r (M:B group#(A->B->B)) f b t n.
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b /\ CARD b = 2 /\
        t IN ring_carrier r /\ n IN ring_carrier r /\
        (!x. x IN group_carrier(FST M)
             ==> group_mul (FST M)
                  (group_div (FST M) (f(f x)) (SND M t (f x)))
                  (SND M n x) = group_id(FST M))
        ==> !x. x IN group_carrier(FST M)
                ==> SND M (ring_sub r (module_trace r M f) t) (f x) =
                    SND M (ring_sub r (module_det r M f) n) x`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`;
    `t:A`; `n:A`] THEN
  STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_trace r (G:B group,e:A->B->B) f IN ring_carrier r /\
    module_det r (G,e) f IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[MODULE_TRACE]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_basis]) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`;
                   `b:B->bool`] MODULE_ENDOMORPHISM_MATRIX_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`;
                   `b:B->bool`; `a:B->B->A`] MODULE_DET_BASIS) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(G:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`]
    MODULE_CAYLEY_HAMILTON_DIM_2) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!y. y IN group_carrier G ==> (f:B->B) y IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism r ((G:B group,e:A->B->B),(G,e)) f` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_SUB_SMUL; MODULE_NEG_SMUL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma2 THEN
  EXISTS_TAC `(f:B->B)(f x)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN ASM_SMT_TAC[MODULE_SMUL]);;

let MODULE_BASIS_SMUL_EQ_ID = prove
 (`!r (M:B group#(A->B->B)) b p c.
        integral_domain r /\ module r M /\ FINITE b /\ module_basis r M b /\
        p IN b /\ c IN ring_carrier r /\ SND M c p = group_id(FST M)
        ==> c = ring_0 r`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`; `p:B`; `c:A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_BASIS_TORSION_FREE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [module_basis]) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`]
    MODULE_INDEPENDENT_NONZERO) THEN
  ASM_REWRITE_TAC[FST; TRIVIAL_RING_10] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[INTEGRAL_DOMAIN_NONTRIVIAL]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_SING; module_torsion; IN_ELIM_THM] THEN
  ASM_MESON_TAC[SUBSET]);;

let MODULE_TRACE_EQ_QUADRATIC_DET_DIM_2 = prove
 (`!r (M:B group#(A->B->B)) f b a d.
        integral_domain r /\ module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b /\ CARD b = 2 /\
        a IN ring_carrier r /\ module_det r M f = d /\ ~(d = ring_0 r) /\
        (!x. x IN group_carrier(FST M)
             ==> group_mul (FST M)
                  (group_div (FST M) (f(f x)) (SND M a (f x)))
                  (SND M d x) = group_id(FST M))
        ==> module_trace r M f = a`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`;
    `a:A`; `d:A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun mth ->
  let ths = map (fun th -> MATCH_MP th mth)
    [MODULE_MUL_SMUL; MODULE_SMUL_MUL; MODULE_SMUL_DIV; MODULE_SMUL_ID;
     MODULE_0_SMUL; MODULE_SMUL] in
  SUBGOAL_THEN
   `module_trace r (G:B group,e:A->B->B) f IN ring_carrier r /\
    module_det r (G,e) f IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[MODULE_TRACE]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_basis]) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`;
                   `b:B->bool`] MODULE_ENDOMORPHISM_MATRIX_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`;
                   `b:B->bool`; `a:B->B->A`] MODULE_DET_BASIS) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`;
                 `a:A`; `d:A`] MODULE_TRACE_DET_QUADRATIC_DIM_2) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ASM_SIMP_TAC[RING_SUB_REFL; MATCH_MP MODULE_0_SMUL mth] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub r (module_trace r (G:B group,e:A->B->B) f) a = ring_0 r`
  MP_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_SUB_EQ_0]] THEN
  ABBREV_TAC `u = ring_sub r (module_trace r (G:B group,e:A->B->B) f) a` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_SUB]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `u:A`; `d:A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `?p:B. p IN b` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN DISCH_TAC THEN
    UNDISCH_TAC `CARD(b:B->bool) = 2` THEN
    ASM_REWRITE_TAC[CARD_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[FST; SND] (ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`; `p:B`]
    MODULE_BASIS_SMUL_EQ_ID)) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(p:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_BASIS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN group_carrier G ==> (f:B->B) y IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism r ((G:B group,e:A->B->B),(G,e)) f` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP MODULE_SMUL mth) THEN
  SUBGOAL_THEN
   `(f:B->B) p IN group_carrier G /\ f (f p) IN group_carrier G /\
    (e:A->B->B) a (f p) IN group_carrier G /\ e d p IN group_carrier G /\
    group_div G (f (f p)) (e a (f p)) IN group_carrier G /\
    e u (e d p) IN group_carrier G /\ e u (f (f p)) IN group_carrier G /\
    e u (e a (f p)) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_SMT_TAC[GROUP_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->B->B) u (e a (f(p:B))) = group_id G` ASSUME_TAC THENL
   [MP_TAC(SPECL [`u:A`; `a:A`; `(f:B->B) p`]
      (MATCH_MP MODULE_SMUL_SMUL_SYM mth)) THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID mth];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(e:A->B->B) u (group_mul G (group_div G ((f:B->B)(f p)) (e a (f p)))
                               (e d p))` THEN
  CONJ_TAC THENL
   [ASSUM_LIST(fun asl -> SIMP_TAC(ths @
      [GROUP_MUL; GROUP_DIV; GROUP_DIV_REFL; GROUP_MUL_LID; GROUP_ID] @
      filter (fun th -> not(free_in `group_mul (G:B group)` (concl th))) asl));
    ASM_SIMP_TAC[] THEN ASM_SIMP_TAC ths]));;
