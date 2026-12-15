(* ========================================================================= *)
(* MODULE_DIMENSION_SELMER_LE is the linear algebra: for k-linear maps res v *)
(* from a finite-dimensional M and submodules L v, the subspace cut out by   *)
(* res v x IN L v (v in S) has dimension at most that of the subspace cut    *)
(* out by res v x = 0 plus the sum of the dim L v. It maps the first         *)
(* subspace to product_module S (L v), with the second as kernel             *)
(* (MODULE_DIMENSION_KERNEL_IMAGE and MODULE_DIMENSION_PRODUCT_MODULE).      *)
(* MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE (a module homomorphism into a     *)
(* product, componentwise) is a general lemma, in Library/modules.ml.        *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

needs "FLT/twcount.ml";;

(* ------------------------------------------------------------------------- *)
(* Linear algebra: a module homomorphism into a product, and the             *)
(* dimension of a subspace cut out by local conditions.                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_DIMENSION_SELMER_LE = prove
 (`!k (M:B group#(K->B->B)) (N:W->C group#(K->C->C)) res L S.
        field k /\ module k M /\ finitely_generated_module k M /\ FINITE S /\
        (!v. v IN S
             ==> module k (N v) /\ module_homomorphism k (M,N v) (res v) /\
                 submodule k (N v) (L v) /\
                 finitely_generated_module k
                   (subgroup_generated (FST(N v)) (L v),SND(N v)))
        ==> module_dimension k
              (subgroup_generated (FST M)
                 {x | x IN group_carrier(FST M) /\
                      !v. v IN S ==> res v x IN L v},SND M) <=
            module_dimension k
              (subgroup_generated (FST M)
                 {x | x IN group_carrier(FST M) /\
                      !v. v IN S ==> res v x = group_id(FST(N v))},SND M) +
            nsum S (\v. module_dimension k
                          (subgroup_generated (FST(N v)) (L v),SND(N v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `sel = {x | x IN group_carrier(FST(M:B group#(K->B->B))) /\
                         !v. v IN S ==> (res:W->B->C) v x IN L v}` THEN
  ABBREV_TAC `str = {x | x IN group_carrier(FST(M:B group#(K->B->B))) /\
                         !v. v IN S ==> (res:W->B->C) v x =
                                group_id(FST((N:W->C group#(K->C->C)) v))}` THEN
  SUBGOAL_THEN
   `!v. v IN S
        ==> (L v) subgroup_of FST((N:W->C group#(K->C->C)) v) /\
            module k (subgroup_generated (FST(N v)) (L v),SND(N v))`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(v:W) IN S`) o SPEC `v:W` o
      check (is_forall o concl)) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `FST((N:W->C group#(K->C->C)) v)`;
                     `SND((N:W->C group#(K->C->C)) v)`; `(L:W->C->bool) v`]
        SUBMODULE_IMP_SUBGROUP) THEN
      ASM_REWRITE_TAC[PAIR];
      MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN S ==> group_id(FST((N:W->C group#(K->C->C)) v)) IN L v`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule k (M:B group#(K->B->B)) sel /\ submodule k M str /\
    str SUBSET sel`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "sel" THEN MATCH_MP_TAC SUBMODULE_SELMER_SET THEN
      EXISTS_TAC `N:W->C group#(K->C->C)` THEN ASM_SIMP_TAC[];
      EXPAND_TAC "str" THEN
      MP_TAC(ISPECL [`k:K ring`; `M:B group#(K->B->B)`;
                     `N:W->C group#(K->C->C)`; `res:W->B->C`;
                     `\v. {group_id(FST((N:W->C group#(K->C->C)) v))}`;
                     `S:W->bool`] SUBMODULE_SELMER_SET) THEN
      REWRITE_TAC[IN_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `v:W` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `FST((N:W->C group#(K->C->C)) v)`;
                     `SND((N:W->C group#(K->C->C)) v)`] SUBMODULE_TRIVIAL) THEN
      ASM_SIMP_TAC[PAIR];
      MAP_EVERY EXPAND_TAC ["sel"; "str"] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sel subgroup_of FST(M:B group#(K->B->B)) /\
    module k (subgroup_generated (FST M) sel,SND M) /\
    finitely_generated_module k (subgroup_generated (FST M) sel,SND M) /\
    module k (subgroup_generated (FST M) str,SND M)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `FST(M:B group#(K->B->B))`;
                     `SND(M:B group#(K->B->B))`; `sel:B->bool`]
        SUBMODULE_IMP_SUBGROUP) THEN
      ASM_REWRITE_TAC[PAIR];
      MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR];
      MP_TAC(ISPECL [`k:K ring`; `FST(M:B group#(K->B->B))`;
                     `SND(M:B group#(K->B->B))`; `sel:B->bool`]
        FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC FINITELY_GENERATED_MODULE_SUBMODULE THEN
      ASM_SIMP_TAC[FIELD_IMP_NOETHERIAN_RING];
      MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR]];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = product_module S
          (\v. subgroup_generated (FST((N:W->C group#(K->C->C)) v)) (L v),
               SND(N v))` THEN
  SUBGOAL_THEN
   `module k (P:(W->C)group#(K->(W->C)->W->C)) /\
    finitely_generated_module k P /\
    module_dimension k P =
    nsum S (\v. module_dimension k
                  (subgroup_generated (FST((N:W->C group#(K->C->C)) v)) (L v),
                   SND(N v)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC MODULE_DIMENSION_PRODUCT_MODULE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k
      ((subgroup_generated (FST(M:B group#(K->B->B))) sel,SND M),
       (P:(W->C)group#(K->(W->C)->W->C)))
      (\x. RESTRICTION S (\v. (res:W->B->C) v x))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `P = (subgroup_generated
             (FST(product_module S (N:W->C group#(K->C->C))))
             (cartesian_product S L),
           SND(product_module S N))`
    SUBST1_TAC THENL
     [EXPAND_TAC "P" THEN REWRITE_TAC[product_module; PAIR_EQ; FST; SND] THEN
      MP_TAC(ISPECL [`S:W->bool`; `\v. FST((N:W->C group#(K->C->C)) v)`;
                     `L:W->C->bool`] PRODUCT_GROUP_SUBGROUP_GENERATED) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; FST] THEN
      EXPAND_TAC "sel" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      SIMP_TAC[RESTRICTION; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `subgroup_generated (FST(M:B group#(K->B->B))) sel`;
                 `SND(M:B group#(K->B->B))`;
                 `FST(P:(W->C)group#(K->(W->C)->W->C))`;
                 `SND(P:(W->C)group#(K->(W->C)->W->C))`;
                 `\x. RESTRICTION S (\v. (res:W->B->C) v x)`]
    MODULE_DIMENSION_KERNEL_IMAGE) THEN
  ASM_REWRITE_TAC[PAIR] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_kernel (subgroup_generated (FST(M:B group#(K->B->B))) sel,
                  FST(P:(W->C)group#(K->(W->C)->W->C)))
                 (\x. RESTRICTION S (\v. (res:W->B->C) v x)) = str`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "P" THEN
    SIMP_TAC[group_kernel; product_module; FST; PRODUCT_GROUP;
             CONJUNCT2 SUBGROUP_GENERATED; RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    MAP_EVERY EXPAND_TAC ["sel"; "str"] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subgroup_generated (subgroup_generated (FST(M:B group#(K->B->B))) sel) str =
    subgroup_generated (FST M) str`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension k
      (subgroup_generated (FST(P:(W->C)group#(K->(W->C)->W->C)))
         (group_image (subgroup_generated (FST(M:B group#(K->B->B))) sel,FST P)
            (\x. RESTRICTION S (\v. (res:W->B->C) v x))),SND P) <=
    module_dimension k P`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`;
       `subgroup_generated (FST(P:(W->C)group#(K->(W->C)->W->C)))
          (group_image (subgroup_generated (FST(M:B group#(K->B->B))) sel,
                        FST P)
             (\x. RESTRICTION S (\v. (res:W->B->C) v x)))`;
       `SND(P:(W->C)group#(K->(W->C)->W->C))`;
       `FST(P:(W->C)group#(K->(W->C)->W->C))`;
       `SND(P:(W->C)group#(K->(W->C)->W->C))`; `\x:W->C. x`]
      MODULE_DIMENSION_KERNEL_TRIVIAL_LE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR] THEN
      MP_TAC(ISPECL [`k:K ring`;
                     `subgroup_generated (FST(M:B group#(K->B->B))) sel`;
                     `SND(M:B group#(K->B->B))`;
                     `FST(P:(W->C)group#(K->(W->C)->W->C))`;
                     `SND(P:(W->C)group#(K->(W->C)->W->C))`;
                     `\x. RESTRICTION S (\v. (res:W->B->C) v x)`]
        SUBMODULE_GROUP_IMAGE) THEN
      ASM_REWRITE_TAC[PAIR];
      MP_TAC(ISPECL [`k:K ring`; `P:(W->C)group#(K->(W->C)->W->C)`;
                     `P:(W->C)group#(K->(W->C)->W->C)`;
                     `group_image (subgroup_generated
                                   (FST(M:B group#(K->B->B))) sel,
                                   FST(P:(W->C)group#(K->(W->C)->W->C)))
                        (\x. RESTRICTION S (\v. (res:W->B->C) v x))`;
                     `\x:W->C. x`] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_ARITH_TAC);;
