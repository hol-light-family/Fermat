(* Pruned for this repository: 4 of the 44 theorems of this file are kept.   *)

needs "FLT/mf_eisbasis.ml";;
let mf_eisdim_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

let FSPACE_MODULAR_FORM = prove
 (`!k G. G SUBSET group_carrier modular_group
  ==> fspace {f | modular_form k G f}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fspace; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_ALT; MODULAR_FORM_MULT_0];
    REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_CMUL THEN
    ASM_REWRITE_TAC[GSYM MODULAR_FORM_ALT; ETA_AX];
    ASM_MESON_TAC[MODULAR_FORM_EQ]]);;

let FSPACE_CUSP_FORM = prove
 (`!k G. G SUBSET group_carrier modular_group
  ==> fspace {f | cusp_form k G f}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fspace; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CUSP_FORM_ZERO];
    REPEAT STRIP_TAC THEN REWRITE_TAC[CUSP_FORM_ALT] THEN
    MATCH_MP_TAC CUSP_FORM_MULT_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC CUSP_FORM_MULT_CMUL THEN
    ASM_REWRITE_TAC[GSYM CUSP_FORM_ALT; ETA_AX];
    ASM_MESON_TAC[CUSP_FORM_EQ]]);;

let CUSP_FORM_CHAR_GAMMA1 = prove
 (`!N k chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f
        ==> cusp_form k (congruence_subgroup_1 N) f`,
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; CUSP_FORM_ALT; cusp_form_mult] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_MAT2] THEN MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_mat2 a b c d IN congruence_subgroup_0 N` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA1_SUBSET_GAMMA0; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MAT2_COMPONENT] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`N:num`; `chi:num->complex`; `d:int`; `1`]
         DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_mat2 a b c d IN congruence_subgroup_1 N` THEN
    SIMP_TAC[IN_GAMMA1];
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]]);;

let CHARPROJ_CUSP_FORM = prove
 (`!N k chi f.
        ~(N = 0) /\ dirichlet_character N chi /\
            cusp_form k (congruence_subgroup_1 N) f
        ==> cusp_form_char k N chi (charproj N k chi f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `modular_form k (congruence_subgroup_1 N) f` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM]; ALL_TAC] THEN
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult] THEN
  ASM_SIMP_TAC[CHARPROJ_SLASH] THEN
  SUBGOAL_THEN
   `charproj N k chi f =
    \w. inv(Cx(&(phi N))) *
        vsum {d | d < N /\ coprime(d,N)}
             (\d. cnj(chi d) * diamond N k (&d) f w)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; charproj]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. d IN {d | d < N /\ coprime(d,N)}
                    ==> gamma0d N (&d) IN group_carrier modular_group`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GAMMA0D_SL2Z THEN ASM_REWRITE_TAC[GSYM num_coprime];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[CUSP_FORM_ALT; cusp_form_mult]
   (ASSUME `cusp_form k (congruence_subgroup_1 N) f`)) THEN
  STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN REWRITE_TAC[FINITE_UNITS_MOD] THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    REWRITE_TAC[diamond; ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN
    ASM_SIMP_TAC[SL2Z_DET_POS];
    ALL_TAC] THEN
  X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`modular_slash (&k) A (\w. inv(Cx(&(phi N))) *
                               vsum {d | d < N /\ coprime(d,N)}
                                    (\d. cnj(chi d) * diamond N k (&d) f w))`;
    `\z. inv(Cx(&(phi N))) *
         vsum {d | d < N /\ coprime(d,N)}
              (\d. cnj((chi:num->complex) d) *
                   modular_slash (&k)
                       (ring_matrix_mul integer_ring (gamma0d N (&d)) A) f z)`]
    VANISHING_AT_INFINITY_EQ) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SIMP_TAC[SLASH_CMUL_VSUM; FINITE_UNITS_MOD; ETA_AX] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    DISCH_TAC THEN REWRITE_TAC[diamond] THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SLASH_MUL_SL2Z THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VANISHING_AT_INFINITY_CMUL THEN
  MATCH_MP_TAC VANISHING_AT_INFINITY_VSUM THEN
  REWRITE_TAC[FINITE_UNITS_MOD] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC VANISHING_AT_INFINITY_CMUL THEN REWRITE_TAC[ETA_AX] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC MAT2_MUL_IN_SL2Z THEN
  ASM_SIMP_TAC[]);;
the_interface := mf_eisdim_saved_interface;;
