(* Pruned for this repository: 1 of the 76 theorems of this file is kept.    *)

needs "FLT/mf_eis2char.ml";;
let mf_eis2basis_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Weight 2 dilates: modularity at level N.                                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_CHAR_DILATE_LIFT = prove
 (`!k N0 N d chi0 chi f.
        ~(N0 = 0) /\ ~(N = 0) /\ ~(d = 0) /\ (N0 * d) divides N /\
        dirichlet_character N0 chi0 /\
        (!a. coprime(a,N) ==> chi a = chi0 a) /\
        modular_form_char k N0 chi0 f
        ==> modular_form_char k N chi (\z. f(Cx(&d) * z))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(SPEC `k:num` SLASH_DILATE)] THEN
  ABBREV_TAC `(X:mat2) = (ring_mat2 (&d) (&0) (&0) (&1):mat2)` THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (X:mat2)` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_RZERO;
                INT_SUB_RZERO;
                INT_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `modular_form_char k N0 chi0 f` THEN
  REWRITE_TAC[MODULAR_FORM_CHAR_MULT; modular_form_mult] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_SLASH];
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(A:mat2) IN congruence_subgroup_0 (N0 * d)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_MONO; SUBSET]; ALL_TAC] THEN
    MP_TAC(SPECL [`N0:num`; `d:num`; `A:mat2`] GAMMA0_DILATE_CONJ_D) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (A:mat2) /\
        &0 < ring_matrix_det integer_ring (B:mat2)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SL2Z_DET_POS; GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM SLASH_MUL] THEN ASM_SIMP_TAC[SLASH_MUL] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `modular_slash (&k) X
         (\w. chi0 (num_of_int (((B:mat2)$2$2) rem &N0)) *
          (f:complex->complex) w) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SLASH_CMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `A:mat2`] GAMMA0_D_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `N0:num`; `chi0:num->complex`; `(A:mat2)$2$2`]
      ZCHAR_DIVISOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(N0 * d) divides N` THEN CONV_TAC NUMBER_RULE;
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC];
    MP_TAC(SPECL [`k:num`; `X:mat2`; `f:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN ASM_SIMP_TAC[]]);;

the_interface := mf_eis2basis_saved_interface;;
