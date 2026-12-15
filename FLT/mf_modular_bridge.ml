(* Pruned for this repository: 1 of the 8 theorems of this file is kept.     *)

needs "Modular/newforms.ml";;
needs "FLT/mf_bridge_base.ml";;
needs "FLT/mf_heckealgeigen.ml";;

let mf_modular_bridge_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Hecke relations for a sequence of coefficients (heckerel) and         *)
(* normalized eigenforms.                                                    *)
(* ------------------------------------------------------------------------- *)

let MF_BRIDGE_HECKEREL_EIGENFORM = prove
 (`!N k chi f.
        ~(N = 0) /\ 1 <= k /\ dirichlet_character N chi /\
        f IN cusp_forms_character (&k) N chi /\
        qcoefficient (&1) f 1 = Cx(&1)
        ==> (heckerel chi k (qcoefficient (&1) f) <=>
             !n. ~(n = 0)
                 ==> ?c. !z. z IN upper_halfplane
                             ==> hecke_operator_level N n (&k) f z =
                                 c * f z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form_char k N chi f` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cusp_form_char]; ALL_TAC] THEN
  SUBGOAL_THEN `f IN modular_forms_character (&k) N chi` ASSUME_TAC THENL
   [UNDISCH_TAC `f IN cusp_forms_character (&k) N chi` THEN
    SIMP_TAC[IN_CUSP_FORMS_CHARACTER; IN_MODULAR_FORMS_CHARACTER;
             CUSP_FORMS_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n z. ~(n = 0) /\ z IN upper_halfplane
          ==> heckew chi n k f z = hecke_operator_level N n (&k) f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MF_BRIDGE_HECKEW_MODULAR_FORMS_CHARACTER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    EIGENFORM_IFF_HECKEREL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:complex` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
  ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_SIMP_TAC[]);;

the_interface := mf_modular_bridge_saved_interface;;
