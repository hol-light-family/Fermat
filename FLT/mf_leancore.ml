(* ========================================================================= *)
(* Dilations and finite dimension.                                           *)
(*                                                                           *)
(*   ring_mat2 (&d) (&0) (&0) (&1) acts on the upper half-plane by z |-> d   *)
(*   z; qexpand d is q |-> q^d on coefficient sequences.                     *)
(*                                                                           *)
(*   QCOEFF_COMP_HECKE_DIAG_MATRIX: the q-coefficients of f(d z) are qexpand *)
(*   d of those of f.                                                        *)
(*                                                                           *)
(*   GAMMA0_CUSP_FORMS_FINITE_DIM: the space has a finite basis              *)
(*   (fspace_finite_dim), from FSPACE_FDIMLE_FINITE_DIM.                     *)
(*                                                                           *)
(* Proofs. The dilation theorem is QCOEFF_DILATE_QEXP1. A maximal            *)
(* independent subset of a space with fdimle d spans it                      *)
(* (FINDEP_INSERT_OUTSIDE_SPAN, FINDEP_CARD_LE).                             *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 20 theorems of this file are kept.   *)

needs "FLT/mf_sturmcong.ml";;
let mf_leancore_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* ring_mat2 (&d) (&0) (&0) (&1) acts by z |-> d z: the q-coefficients of    *)
(* f(d z) and finite dimension at Gamma0(N).                                 *)
(* ------------------------------------------------------------------------- *)

let MOEBIUS_HECKE_DIAG_MATRIX = prove
 (`!d z. fractional_linear (ring_mat2 (&d) (&0) (&0) (&1)) z = Cx(&d) * z`,
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
              COMPLEX_DIV_1]);;

(* qexpand: q |-> q^d on coefficient sequences *)

let qexpand = new_definition
 `qexpand d (a:num->complex) =
    \n. if d divides n then a (n DIV d) else Cx(&0)`;;

let QCOEFF_COMP_HECKE_DIAG_MATRIX = prove
 (`!d f. ~(d = 0) /\ qexp1 f
         ==> qcoefficient (&1)
             (\z. f(fractional_linear (ring_mat2 (&d) (&0) (&0) (&1)) z)) =
             qexpand d (qcoefficient (&1) f)`,
  SIMP_TAC[MOEBIUS_HECKE_DIAG_MATRIX; QCOEFF_DILATE_QEXP1; qexpand]);;

(* Finite dimension, for a space of functions compared on the upper
   half-plane *)

let fspace_finite_dim = new_definition
 `fspace_finite_dim (S:(complex->complex)->bool) <=>
    ?B. FINITE B /\ fbasis S B`;;

let VSUM_SPAN_MEMBER = prove
 (`!(B:(complex->complex)->bool) f.
        FINITE B /\ f IN B ==> ?c. !z. vsum B (\b. c b * b z) = f z`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\b:complex->complex. if b = f then Cx(&1) else Cx(&0)` THEN
  X_GEN_TAC `z:complex` THEN
  TRANS_TAC EQ_TRANS
   `vsum B (\b:complex->complex. if b = f then f z else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:complex->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ASM_REWRITE_TAC[VSUM_DELTA]]);;

let FINDEP_INSERT_OUTSIDE_SPAN = prove
 (`!B f. findep B /\
         ~(?c. !z. z IN upper_halfplane ==> f z = vsum B (\b. c b * b z))
         ==> findep (f INSERT B)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(f:complex->complex) IN B` THENL
   [ASM_SIMP_TAC[SET_RULE `(x:A) IN s ==> x INSERT s = s`]; ALL_TAC] THEN
  REWRITE_TAC[findep] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind")) (LABEL_TAC "nsp")) THEN
  ASM_REWRITE_TAC[FINITE_INSERT] THEN
  X_GEN_TAC `c:(complex->complex)->complex` THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN DISCH_TAC THEN
  SUBGOAL_THEN `c (f:complex->complex) = Cx(&0)` ASSUME_TAC THENL
   [ASM_CASES_TAC `c (f:complex->complex) = Cx(&0)` THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "nsp" MP_TAC THEN REWRITE_TAC[] THEN
    EXISTS_TAC `\b:complex->complex. --(c b / c f)` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `vsum B (\b. --(c b / c f) * b z) =
      --inv(c f) * vsum B (\b. c (b:complex->complex) * b z)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[complex_div] THEN
      CONV_TAC COMPLEX_RING;
      UNDISCH_TAC `~(c (f:complex->complex) = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `b:complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "ind" (MP_TAC o SPEC `c:(complex->complex)->complex`) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let FSPACE_FDIMLE_FINITE_DIM = prove
 (`!d S. fspace S /\ fdimle d S ==> fspace_finite_dim S`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fspace_finite_dim] THEN
  MP_TAC(ISPEC `\n. ?B. B SUBSET S /\ findep B /\ CARD B = n` num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `0` THEN EXISTS_TAC `{}:(complex->complex)->bool` THEN
      REWRITE_TAC[EMPTY_SUBSET; CARD_CLAUSES; findep; FINITE_EMPTY;
                  NOT_IN_EMPTY];
      EXISTS_TAC `d:num` THEN ASM_MESON_TAC[FINDEP_CARD_LE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `B:(complex->complex)->bool` STRIP_ASSUME_TAC)
    (LABEL_TAC "max"))) THEN
  EXISTS_TAC `B:(complex->complex)->bool` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[findep]; ALL_TAC] THEN
  ASM_REWRITE_TAC[fbasis] THEN X_GEN_TAC `f:complex->complex` THEN
  DISCH_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((f:complex->complex) IN B)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`B:(complex->complex)->bool`; `f:complex->complex`]
           VSUM_SPAN_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[findep];
    ALL_TAC] THEN
  REMOVE_THEN "max" (MP_TAC o SPEC `CARD((f:complex->complex) INSERT B)`) THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [EXISTS_TAC `(f:complex->complex) INSERT B` THEN
    ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    MATCH_MP_TAC FINDEP_INSERT_OUTSIDE_SPAN THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `FINITE(B:(complex->complex)->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[findep]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_CLAUSES] THEN ARITH_TAC]);;

let GAMMA0_CUSP_FORMS_FINITE_DIM = prove
 (`!N k. ~(N = 0)
  ==> fspace_finite_dim {f | cusp_form k (congruence_subgroup_0 N) f}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FSPACE_FDIMLE_FINITE_DIM THEN
  EXISTS_TAC `(CARD (group_cosets modular_group (congruence_subgroup_0 N)) * k)
      DIV 12 + 1` THEN
  ASM_SIMP_TAC[FDIMLE_CUSP_GAMMA0; FSPACE_CUSP_GAMMA0]);;

let QCOEFF_LEVEL_ONE_MUL_0 = prove
 (`!k l f g. modular_form k (group_carrier modular_group) f /\
  modular_form l (group_carrier modular_group) g
             ==> qcoefficient (&1) (\z. f z * g z) 0 =
                 qcoefficient (&1) f 0 * qcoefficient (&1) g 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `l:num`; `f:complex->complex`;
                `g:complex->complex`] QCOEFF_LEVEL_ONE_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NUMSEG_SING; VSUM_SING; SUB_0]);;

let QCOEFF_0_E4E6_MONOMIAL = prove
 (`!a b. qcoefficient (&1)
  (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b) 0 =
         Cx(&1)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `modular_form 4 (group_carrier modular_group) (eisenstein_e 4) /\
       modular_form 6 (group_carrier modular_group) (eisenstein_e 6)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[EISNORM_MODULAR_FORM; ARITH]; ALL_TAC] THEN
  MP_TAC(SPECL [`a * 4`; `b * 6`; `\z. eisenstein_e 4 z pow a`;
                `\z. eisenstein_e 6 z pow b`] QCOEFF_LEVEL_ONE_MUL_0) THEN
  ASM_SIMP_TAC[MODULAR_FORM_POW; ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`4`; `eisenstein_e 4`; `a:num`] QCOEFF_LEVEL_ONE_POW_0) THEN
  MP_TAC(SPECL [`6`; `eisenstein_e 6`; `b:num`] QCOEFF_LEVEL_ONE_POW_0) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  SIMP_TAC[QCOEFF_EISNORM; ARITH; EISNCOEFF_0; COMPLEX_POW_ONE;
           COMPLEX_MUL_LID]);;
the_interface := mf_leancore_saved_interface;;
