(* Pruned for this repository: 1 of the 6 theorems of this file is kept.     *)

needs "FLT/contlocal.ml";;
needs "FLT/procyclic.ml";;

(* ------------------------------------------------------------------------- *)
(* Unramified classes. For a closed subgroup N of a profinite group, the     *)
(* restriction of the class of a continuous 1-cocycle z to N is trivial iff  *)
(* z is a coboundary on N, that is z(g) = g m - m on N for some m            *)
(* (GROUP_CONTINUOUS_RESTRICTION_1_TRIVIAL, by                               *)
(* GROUP_CONTINUOUS_RESTRICTION_1_CROSSED). For N closed and normal,         *)
(* GROUP_CONTINUOUS_INFLATION_RESTRICTION_CLOSED identifies the unramified   *)
(* classes, the image of inflation, with the kernel of restriction, so they  *)
(* are the classes of the continuous 1-cocycles vanishing on N: subtract the *)
(* coboundary of m (GROUP_UNRAMIFIED_COHOMOLOGY_1_CLASSES). If G/N has a     *)
(* procyclic presentation and M is finite, the unramified classes are the    *)
(* image under inflation of the finite H^1_cont(G/N, M^N)                    *)
(* (FINITE_GROUP_UNRAMIFIED_COHOMOLOGY, next to                              *)
(* CARD_GROUP_UNRAMIFIED_COHOMOLOGY). Over a finite field, finite modules    *)
(* are finitely generated, so the count #H^1_ur = #H^0_cont                  *)
(* (CARD_GROUP_UNRAMIFIED_COHOMOLOGY_0) gives dim H^1_ur = dim H^0_cont      *)
(* (MODULE_DIMENSION_GROUP_UNRAMIFIED_COHOMOLOGY, by                         *)
(* MODULE_DIMENSION_EQ_FROM_CARD).                                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_DIMENSION_GROUP_UNRAMIFIED_COHOMOLOGY = prove
 (`!k G (top:K topology) N s p (M:B group#(A->B->B)) (act:K->B->B).
        field k /\ FINITE(ring_carrier k) /\
        profinite_group G top /\ discrete_group_module k G top M act /\
        N normal_subgroup_of G /\ closed_in top N /\
        procyclic_presentation (quotient_group G N)
         (quotient_topology (top,right_coset G N)) s p /\
        FINITE(group_carrier(FST M))
        ==> finitely_generated_module k
              (subgroup_generated
                 (FST(group_continuous_cohomology G top M act 1))
                 (group_unramified_cohomology G top N M act),
               SND(group_continuous_cohomology G top M act 1)) /\
            module_dimension k
              (subgroup_generated
                 (FST(group_continuous_cohomology G top M act 1))
                 (group_unramified_cohomology G top N M act),
               SND(group_continuous_cohomology G top M act 1)) =
            module_dimension k (group_continuous_cohomology G top M act 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`; `N:K->bool`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
    SUBMODULE_GROUP_UNRAMIFIED_COHOMOLOGY) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`; `N:K->bool`;
                 `s:K->bool`; `p:num->(K->bool)->int`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] FINITE_GROUP_UNRAMIFIED_COHOMOLOGY) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`; `N:K->bool`;
                 `s:K->bool`; `p:num->(K->bool)->int`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] CARD_GROUP_UNRAMIFIED_COHOMOLOGY_0) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
    GROUP_CONTINUOUS_COHOMOLOGY_0) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `0`]
    MODULE_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
    MODULE_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`group_unramified_cohomology G (top:K topology) N
              (M:B group#(A->B->B)) (act:K->B->B)`,
           `u:(((num->K)->B)->bool)->bool`) THEN
  SPEC_TAC(`group_continuous_cohomology G (top:K topology)
              (M:B group#(A->B->B)) (act:K->B->B) 0`,
           `H0:(((num->K)->B)->bool)group#(A->(((num->K)->B)->bool)->
                                            ((num->K)->B)->bool)`) THEN
  SPEC_TAC(`group_continuous_cohomology G (top:K topology)
              (M:B group#(A->B->B)) (act:K->B->B) 1`,
           `H1:(((num->K)->B)->bool)group#(A->(((num->K)->B)->bool)->
                                            ((num->K)->B)->bool)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`G1:(((num->K)->B)->bool)group`;
    `e1:A->(((num->K)->B)->bool)->((num->K)->B)->bool`;
    `G0:(((num->K)->B)->bool)group`;
    `e0:A->(((num->K)->B)->bool)->((num->K)->B)->bool`;
    `u:(((num->K)->B)->bool)->bool`] THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `module (k:A ring)
      (subgroup_generated (G1:(((num->K)->B)->bool)group) u,e1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    DISCH_TAC] THEN
  MATCH_MP_TAC MODULE_DIMENSION_EQ_FROM_CARD THEN
  ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  SUBGOAL_THEN
   `module (k:A ring)
      (subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (G:K group) M (act:K->B->B)),SND M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`;
                   `group_invariants (G:K group) (M:B group#(A->B->B))
                      (act:K->B->B)`] MODULE_SUBMODULE) THEN
    ASM_SIMP_TAC[PAIR; SUBMODULE_GROUP_INVARIANTS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(G0:(((num->K)->B)->bool)group,
                  (e0:A->(((num->K)->B)->bool)->((num->K)->B)->bool))`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (G:K group) M (act:K->B->B)),SND M)`]
    FINITELY_GENERATED_MODULE_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `group_carrier(FST(M:B group#(A->B->B)))` THEN
  ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]);;
