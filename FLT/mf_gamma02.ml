(* Pruned for this repository: 10 of the 77 theorems of this file are kept.  *)

needs "FLT/mf_gamma0idx.ml";;
let mf_gamma02_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

let QEXP1_GAMMA0 = prove
 (`!k N f. modular_form k (congruence_subgroup_0 N) f ==> qexp1 f`,
  REWRITE_TAC[qexp1] THEN MESON_TAC[MODULAR_FORM_GAMMA0_QEXPANSION]);;

(* ------------------------------------------------------------------------- *)
(* The generators F = 2 E_2(2z) - E_2(z) and G = (E_4(z) - E_4(2z))/240.     *)
(* ------------------------------------------------------------------------- *)

let lev2f = new_definition
 `lev2f z = Cx(&2) * mf_e2(Cx(&2) * z) - mf_e2 z`;;

let lev2g = new_definition
 `lev2g z = (eisenstein_e 4 z - eisenstein_e 4 (Cx(&2) * z)) / Cx(&240)`;;

let LEV2F_E2LEVEL = prove
 (`lev2f = \z. --Cx(&1) * e2level 2 z`,
  REWRITE_TAC[FUN_EQ_THM; lev2f; e2level] THEN CONV_TAC COMPLEX_RING);;

let LEV2F_MODULAR_FORM = prove
 (`modular_form 2 (congruence_subgroup_0 2) lev2f`,
  REWRITE_TAC[LEV2F_E2LEVEL] THEN MATCH_MP_TAC MODULAR_FORM_CMUL THEN
  SIMP_TAC[ETA_AX; E2LEVEL_MODULAR_FORM; ARITH_EQ]);;

let EISNORM_GAMMA0_2 = prove
 (`!k. 4 <= k /\ EVEN k
       ==> modular_form k (congruence_subgroup_0 2) (eisenstein_e k) /\
           modular_form k (congruence_subgroup_0 2)
               (\z. eisenstein_e k (Cx(&2) * z))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `modular_form k (congruence_subgroup_0 1) (eisenstein_e k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GAMMA0_1; EISNORM_MODULAR_FORM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_GAMMA0_MONO THEN EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[DIVIDES_1];
    MP_TAC(SPECL [`k:num`; `1`; `2`; `eisenstein_e k`]
      MODULAR_FORM_LEVEL_RAISE) THEN
    ASM_SIMP_TAC[ARITH_EQ; MULT_CLAUSES]]);;

let LEV2G_ALT = prove
 (`lev2g =
  \z. inv(Cx(&240)) * (eisenstein_e 4 z - eisenstein_e 4 (Cx(&2) * z))`,
  REWRITE_TAC[FUN_EQ_THM; lev2g; complex_div; COMPLEX_MUL_SYM]);;

let LEV2G_MODULAR_FORM = prove
 (`modular_form 4 (congruence_subgroup_0 2) lev2g`,
  REWRITE_TAC[LEV2G_ALT] THEN MATCH_MP_TAC MODULAR_FORM_CMUL THEN
  MATCH_MP_TAC MODULAR_FORM_SUB THEN
  SIMP_TAC[ETA_AX; EISNORM_GAMMA0_2; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion calculus for sums and products of functions with qexp1.   *)
(* ------------------------------------------------------------------------- *)

let QEXP1_ADD = prove
 (`!f g. qexp1 f /\ qexp1 g
         ==> qexp1 (\z. f z + g z) /\
             qcoefficient (&1) (\z. f z + g z) =
             \n. qcoefficient (&1) f n + qcoefficient (&1) g n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:complex->complex`; `g:complex->complex`; `Cx(&1)`;
                `Cx(&1)`] QCOEFF_QEXP1_LINEAR) THEN
  MP_TAC(SPECL [`f:complex->complex`; `g:complex->complex`; `Cx(&1)`;
                `Cx(&1)`] QEXP1_LINEAR) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN MESON_TAC[]);;

let QEXP1_SUB = prove
 (`!f g. qexp1 f /\ qexp1 g
         ==> qexp1 (\z. f z - g z) /\
             qcoefficient (&1) (\z. f z - g z) =
             \n. qcoefficient (&1) f n - qcoefficient (&1) g n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[QCOEFF_QEXP1_SUB] THEN
  MP_TAC(SPECL [`f:complex->complex`; `g:complex->complex`; `Cx(&1)`;
                `--Cx(&1)`] QEXP1_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

let QEXP1_MUL = prove
 (`!f g. qexp1 f /\ qexp1 g
         ==> qexp1 (\z. f z * g z) /\
             qcoefficient (&1) (\z. f z * g z) =
             \n. vsum(0..n)
                 (\i. qcoefficient (&1) f i * qcoefficient (&1) g (n - i))`,
  REWRITE_TAC[qexp1] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&1`; `f:complex->complex`; `g:complex->complex`;
                `qcoefficient (&1) f`; `qcoefficient (&1) g`] QCOEFF_MUL) THEN
  MP_TAC(SPECL [`&1`; `f:complex->complex`; `g:complex->complex`;
                `qcoefficient (&1) f`; `qcoefficient (&1) g`] QEXPANSION_MUL)
                THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let QEXP1_LEV2 = prove
 (`qexp1 lev2f /\ qexp1 lev2g /\
   (!k. 4 <= k /\ EVEN k
        ==> qexp1 (eisenstein_e k) /\
            qexp1 (\z. eisenstein_e k (Cx(&2) * z)))`,
  MESON_TAC[QEXP1_GAMMA0; LEV2F_MODULAR_FORM; LEV2G_MODULAR_FORM;
            EISNORM_GAMMA0_2]);;

the_interface := mf_gamma02_saved_interface;;
