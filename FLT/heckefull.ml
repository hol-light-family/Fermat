(* Pruned for this repository: 1 of the 6 theorems of this file is kept.     *)

needs "FLT/heckediacomm.ml";;
needs "FLT/twringfinite.ml";;
needs "FLT/cohh1fg.ml";;

(* ------------------------------------------------------------------------- *)
(* For q prime and s in Gamma_0(M), T_q commutes with cohcarrier_diamond_raw *)
(* s on H1 (COHCARRIER_HECKE_T_DIAMOND_RAW_COMM_PRIME):                      *)
(* cohcarrier_diamond_raw s is cohcarrier_diamond of the class of the lower  *)
(* right entry of s (COHCARRIER_DIAMOND_EQ_RAW), which commutes with T_q by  *)
(* COHCARRIER_HECKE_T_DIAMOND_COMM.                                          *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_T_DIAMOND_RAW_COMM_PRIME = prove
 (`!r M (H:int->bool) l s (V:B group) (e:R->B->B) f.
        ~(M = 0) /\ prime l /\
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        s IN congruence_subgroup_0 M /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_hecke_t M H l (V,e) (cohcarrier_diamond_raw M H s f) =
            cohcarrier_diamond_raw M H s (cohcarrier_hecke_t M H l (V,e) f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t M H l (V,e) f IN
    group_carrier(FST(cohcarrier_h1 M H (V:B group,e:R->B->B))) /\
    ring_of_int (integer_mod_ring M) ((s:int^2^2)$2$2) IN
    group_carrier(unit_group(integer_mod_ring M))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`;
        `V:B group`; `e:R->B->B`] COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
      DISCH_THEN(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      MP_TAC(SPEC `M:num` COHCARRIER_GAMMA0_UNITS) THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
    `e:R->B->B`; `ring_of_int (integer_mod_ring M) ((s:int^2^2)$2$2)`;
    `s:int^2^2`; `f:int^2^2->B`] COHCARRIER_DIAMOND_EQ_RAW) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
    `e:R->B->B`; `ring_of_int (integer_mod_ring M) ((s:int^2^2)$2$2)`;
    `s:int^2^2`; `cohcarrier_hecke_t M H l (V:B group,e:R->B->B) f`]
    COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC COHCARRIER_HECKE_T_DIAMOND_COMM THEN
  EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[]);;
