(* Pruned for this repository: 3 of the 15 theorems of this file are kept.   *)

needs "FLT/mf_level.ml";;
needs "FLT/mf_leancore.ml";;
needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_arith.ml";;

let HECKE_PRIME_UOP_DIAG = prove
 (`!p k f z.
        prime p
        ==> hecke p k f z =
            uop p k f z +
            Cx(&p) pow (k - 1) *
                f(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1)) z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~((ring_mat2 (&p) (&0) (&0) (&1):mat2) IN upmats p)` ASSUME_TAC
  THENL
   [REWRITE_TAC[IN_UPMATS; MAT2_EQ; INT_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[hecke; uop; HNF_PRIME; VSUM_CLAUSES; FINITE_UPMATS] THEN
  REWRITE_TAC[MODULAR_SLASH_NUM; AUTOMORPHY_FACTOR_MAT2; int_of_num_th;
              COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_POW_ONE;
              COMPLEX_INV_1; COMPLEX_MUL_LID] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The q-coefficients of T_p.                                                *)
(* ------------------------------------------------------------------------- *)

let QEXP1_UOP_ADD_DIAG = prove
 (`!p k f. ~(p = 0) /\ 1 <= k /\ qexp1 f
     ==> qexp1 (\z. uop p k f z +
                    Cx(&p) pow (k - 1) *
                        f(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1)) z))
                            /\
         !n. qcoefficient (&1)
               (\z. uop p k f z +
                    Cx(&p) pow (k - 1) *
                        f(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1)) z))
                            n =
             qcoefficient (&1) f (n * p) +
             (if p divides
              n then Cx(&p) pow (k - 1) * qcoefficient (&1) f (n DIV p)
              else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 (uop p k f)` ASSUME_TAC THENL
   [REWRITE_TAC[qexp1] THEN ASM_SIMP_TAC[UOP_QCOEFF_QEXP1] THEN
    MATCH_MP_TAC UOP_QEXPANSION_SERIES THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[qexp1];
    ALL_TAC] THEN
  SUBGOAL_THEN `qexp1
      (\z. f(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MOEBIUS_HECKE_DIAG_MATRIX; QEXP1_DILATE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`uop p k f`;
                 `\z.
                     (f:complex->complex)(fractional_linear
                         (ring_mat2 (&p) (&0) (&0) (&1):mat2) z)`;
                 `Cx(&1)`; `Cx(&p) pow (k - 1)`] QEXP1_LINEAR) THEN
  MP_TAC(ISPECL [`uop p k f`;
                 `\z.
                     (f:complex->complex)(fractional_linear
                         (ring_mat2 (&p) (&0) (&0) (&1):mat2) z)`;
                 `Cx(&1)`; `Cx(&p) pow (k - 1)`] QCOEFF_QEXP1_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[UOP_QCOEFF_QEXP1; QCOEFF_COMP_HECKE_DIAG_MATRIX; qexpand] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[MULT_SYM]);;

let HECKE_PRIME_QCOEFF = prove
 (`!k G f p n.
     prime p /\ ring_mat2 (&1) (&1) (&0) (&1) IN G /\ modular_form k G f /\
         1 <= k
     ==> qcoefficient (&1) (hecke p k f) n =
         qcoefficient (&1) f (n * p) +
         (if p divides
          n then Cx(&p) pow (k - 1) * qcoefficient (&1) f (n DIV p)
          else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `hecke p k f =
    (\z. uop p k f z +
         Cx(&p) pow (k - 1) *
             f(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[HECKE_PRIME_UOP_DIAG];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `f:complex->complex`] QEXP1_UOP_ADD_DIAG) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; QEXP1_MODULAR_FORM_TPOW]; SIMP_TAC[]]);;
