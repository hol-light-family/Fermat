(* Pruned for this repository: 3 of the 14 theorems of this file are kept.   *)

needs "FLT/greenbergwiles.ml";;

(* ------------------------------------------------------------------------- *)
(* The preimage of a submodule t under f has dimension dim(ker f) + dim(im f *)
(* INTER t) (MODULE_DIMENSION_PREIMAGE).                                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_DIMENSION_PREIMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f t.
        field r /\ module r M /\ module r N /\ finitely_generated_module r M /\
        module_homomorphism r (M,N) f /\ submodule r N t
        ==> submodule r M {x | x IN group_carrier(FST M) /\ f x IN t} /\
            module_dimension r
              (subgroup_generated (FST M)
                 {x | x IN group_carrier(FST M) /\ f x IN t},SND M) =
            module_dimension r
              (subgroup_generated (FST M)
               (group_kernel (FST M,FST N) f),SND M) +
            module_dimension r
              (subgroup_generated (FST N) (group_image (FST M,FST N) f INTER t),
               SND N)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                       `e':A->C->C`; `f:B->C`; `t:C->bool`] THEN
  STRIP_TAC THEN
  ABBREV_TAC `pre = {x | x IN group_carrier G /\ (f:B->C) x IN t}` THEN
  SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) pre` ASSUME_TAC THENL
   [EXPAND_TAC "pre" THEN MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
    MAP_EVERY EXISTS_TAC [`H:C group`; `e':A->C->C`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `pre subgroup_of (G:B group) /\ t subgroup_of (H:C group)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `pre:B->bool`]
    MODULE_DIMENSION_QUOTIENT) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:B group) pre`; `e:A->B->B`;
                 `H:C group`; `e':A->C->C`; `f:B->C`]
                   MODULE_DIMENSION_KERNEL_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                   `(H:C group,e':A->C->C)`;
                   `pre:B->bool`; `f:B->C`]
                     MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
    ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (subgroup_generated (G:B group) pre,H:C group) f =
    group_kernel (G,H) (f:B->C) /\
    group_kernel (G,H) (f:B->C) SUBSET pre /\
    group_image (subgroup_generated (G:B group) pre,H:C group) f =
    group_image (G,H) (f:B->C) INTER t`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_kernel; group_image;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    SUBGOAL_THEN `group_id(H:C group) IN t` MP_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    EXPAND_TAC "pre" THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Annihilators. The functionals vanishing on a submodule u of a finitely    *)
(* generated M form a space of dimension dim M - dim u                       *)
(* (MODULE_DIMENSION_ANNIHILATOR of Library/vectorspaces.ml). The common     *)
(* zeros of a set of functionals form a submodule                            *)
(* (SUBMODULE_ANNIHILATOR_SET).                                              *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_ANNIHILATOR_SET = prove
 (`!r (Y:C group#(A->C->C)) (th:B->C->A) s.
        module r Y /\
        (!x. x IN s ==> th x IN group_carrier(FST(dual_module r Y)))
        ==> submodule r Y {y | y IN group_carrier(FST Y) /\
                               !x. x IN s ==> th x y = ring_0 r}`,
  let is_gh th = is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "group_homomorphism")) (concl th) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `H:C group`;
                       `e':A->C->C`; `th:B->C->A`; `s:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN s ==> group_homomorphism
    (H:C group,ring_additive_group r) (th x) /\
                   !a y. a IN ring_carrier r /\ y IN group_carrier H
                         ==> (th:B->C->A) x (e' a y) = ring_mul r a (th x y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(H:C group,e':A->C->C)`; `(th:B->C->A) x`]
      IN_DUAL_MODULE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[module_homomorphism; ring_module] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[GROUP_ID];
    ASM_SMT_TAC[GROUP_ID; group_homomorphism; RING_ADDITIVE_GROUP];
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_gh th then MP_TAC(SPEC `x:B` th) else
                    NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[group_homomorphism] THEN
      ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_NEG_0]];
    MAP_EVERY X_GEN_TAC [`y:C`; `z:C`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_gh th then MP_TAC(SPEC `x:B` th) else
                    NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[group_homomorphism] THEN
      ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_ADD_LZERO; RING_0]];
    MAP_EVERY X_GEN_TAC [`a:A`; `y:C`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_gh th then MP_TAC(SPEC `x:B` th) else
                    NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO]]]);;

(* ------------------------------------------------------------------------- *)
(* Products. A product of submodules is a submodule of the product module    *)
(* (SUBMODULE_CARTESIAN_PRODUCT).                                            *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_CARTESIAN_PRODUCT = prove
 (`!r k (M:K->B group#(A->B->B)) s.
        (!i. i IN k ==> submodule r (M i) (s i))
        ==> submodule r (product_module k M) (cartesian_product k s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> (s:K->B->bool) i subgroup_of FST((M:K->B group#(A->B->B)) i) /\
            !a x. a IN ring_carrier r /\ x IN s i ==> SND(M i) a x IN s i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[submodule];
    ALL_TAC] THEN
  REWRITE_TAC[product_module; submodule] THEN CONJ_TAC THENL
   [REWRITE_TAC[CARTESIAN_PRODUCT_SUBGROUP_OF_PRODUCT_GROUP] THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[cartesian_product; IN_ELIM_THM;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]]);;
