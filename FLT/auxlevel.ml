(* Pruned for this repository: 1 of the 11 theorems of this file is kept.    *)

needs "FLT/heckering.ml";;

(* ------------------------------------------------------------------------- *)
(* AUXLEVEL_LEVEL_LE_TOP: the level relation from N to Nr for all units,     *)
(* with d = 1 or d = r.                                                      *)
(* ------------------------------------------------------------------------- *)

let AUXLEVEL_LEVEL_LE_TOP = prove
 (`!N r d. ~(N = 0) /\ (d = 1 \/ d = r)
           ==> cohcarrier_level_le N (N * r)
                (group_carrier(unit_group(integer_mod_ring N)))
                (group_carrier(unit_group(integer_mod_ring (N * r)))) d`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[cohcarrier_level_le] THEN REPEAT CONJ_TAC THENL
   [CONV_TAC NUMBER_RULE;
    ASM_SIMP_TAC[DIV_MULT] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC NUMBER_RULE;
    X_GEN_TAC `u:int` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT] THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM; INT_REM_POS;
                 INT_OF_NUM_EQ; INT_COPRIME_LREM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`u:int`; `&N:int`] INT_DIVISION) THEN
      ASM_SIMP_TAC[INT_OF_NUM_EQ; INT_ABS_NUM];
      UNDISCH_TAC `coprime(u:int,&(N * r))` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE]]);;
