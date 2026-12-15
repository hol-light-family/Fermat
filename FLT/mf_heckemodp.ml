(* Pruned for this repository: 3 of the 9 theorems of this file are kept.    *)

needs "FLT/mf_heckecomm.ml";;
let mf_heckemodp_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* A proper subspace has smaller orthogonal sets.                            *)
(* ------------------------------------------------------------------------- *)

let IORTH_PROPER_SUBSPACE = prove
 (`!S P V E m f0.
        fspace S /\ iprod S P /\ fspace V /\ V SUBSET S /\
        fspace E /\ E SUBSET V /\ f0 IN V /\
        ~(?e. e IN E /\ !z. z IN upper_halfplane ==> f0 z = e z) /\
        (!G. iorth P V G ==> CARD G <= SUC m)
        ==> !G. iorth P E G ==> CARD G <= m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(G:(complex->complex)->bool) /\ G SUBSET E`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[iorth]; ALL_TAC] THEN
  SUBGOAL_THEN `iorth P V (G:(complex->complex)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC IORTH_MONO THEN EXISTS_TAC `E:(complex->complex)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                 `P:(complex->complex)->(complex->complex)->complex`;
                 `V:(complex->complex)->bool`; `G:(complex->complex)->bool`;
                 `f0:complex->complex`] IORTH_PROJECTION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `g = \z:complex. (f0:complex->complex) z -
        vsum G (\f:complex->complex.
                  (P:(complex->complex)->(complex->complex)->complex)
                    f0 f / P f f * f z)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
  `~(!z. z IN upper_halfplane ==> (g:complex->complex) z = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(?e. e IN E /\ !z. z IN upper_halfplane
        ==> (f0:complex->complex) z = e z)` THEN
    REWRITE_TAC[] THEN
    EXISTS_TAC
     `\z. vsum G (\f:complex->complex.
                    (P:(complex->complex)->(complex->complex)->complex)
                      f0 f / P f f * f z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FSPACE_VSUM_SET THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
      EXPAND_TAC "g" THEN ASM_REWRITE_TAC[COMPLEX_SUB_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                 `P:(complex->complex)->(complex->complex)->complex`;
                 `V:(complex->complex)->bool`; `G:(complex->complex)->bool`;
                 `g:complex->complex`] IORTH_INSERT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(g:complex->complex) INSERT G`) THEN
  ASM_SIMP_TAC[CARD_CLAUSES; LE_SUC]);;

(* ------------------------------------------------------------------------- *)
(* From a monic relation: s is injective on the image of a power of s.       *)
(* ------------------------------------------------------------------------- *)

let HECKEOPS_ITER_KERNEL = prove
 (`!N s n c.
        heckeops N s /\
        (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
               ==> ITER (SUC n) s f z =
                   vsum (0..n) (\k. Cx(real_of_int(c k)) * ITER k s f z))
        ==> ?m. !h. cusp_form 2 (congruence_subgroup_0 N) h /\
                    (!z. z IN upper_halfplane ==> s (ITER m s h) z = Cx(&0))
                    ==> !z. z IN upper_halfplane ==> ITER m s h z = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `d = \k. if k = SUC n then &1 else --((c:num->int) k)` THEN
  SUBGOAL_THEN `?m. ~((d:num->int) m = &0) /\ !j. j < m ==> d j = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `\k. ~((d:num->int) k = &0)` num_WOP) THEN
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    EXISTS_TAC `SUC n` THEN EXPAND_TAC "d" THEN REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `m:num` THEN
  SUBGOAL_THEN `m <= SUC n` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "d" THEN REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int((d:num->int) m) = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `h:complex->complex` THEN STRIP_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `vsum (0..SUC n) (\k. Cx(real_of_int((d:num->int) k)) *
                         ITER k (s:(complex->complex)->complex->complex) h z) =
    Cx(&0)`
  MP_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
    SUBGOAL_THEN
     `vsum (0..n) (\k. Cx(real_of_int((d:num->int) k)) *
                       ITER k (s:(complex->complex)->complex->complex) h z) =
      --vsum (0..n) (\k. Cx(real_of_int(c k)) * ITER k s h z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM VSUM_NEG] THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      EXPAND_TAC "d" THEN
      ASM_SIMP_TAC[ARITH_RULE `k <= n ==> ~(k = SUC n)`; int_neg_th; CX_NEG;
                   COMPLEX_MUL_LNEG];
      ALL_TAC] THEN
    EXPAND_TAC "d" THEN REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LID] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum (0..SUC n) (\k. Cx(real_of_int((d:num->int) k)) *
                         ITER k (s:(complex->complex)->complex->complex) h z) =
    vsum (0..SUC n) (\k. if k = m then Cx(real_of_int(d m)) * ITER m s h z
                         else vec 0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
    ASM_CASES_TAC `k:num < m` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ITER k (s:(complex->complex)->complex->complex) h z = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    SUBGOAL_THEN `k = (k - SUC m) + SUC m` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM ITER_ADD; ITER] THEN
    TRANS_TAC EQ_TRANS
     `ITER (k - SUC m) (s:(complex->complex)->complex->complex)
           (\w. Cx(&0)) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        HECKEOPS_UHP_EQ) THEN
      EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[HECKEOPS_ITER];
      MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        HECKEOPS_ZERO) THEN
      EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[HECKEOPS_ITER; ETA_AX]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0] THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ]);;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms to integral domains.                                        *)
(* ------------------------------------------------------------------------- *)

let PRIME_IDEAL_KERNEL_INTO_DOMAIN = prove
 (`!r r' (f:A->B).
        ring_homomorphism(r,r') f /\ integral_domain r'
        ==> prime_ideal r (ring_kernel(r,r') f)`,
  (* Library/ringtheory.ml *)
  ACCEPT_TAC PRIME_IDEAL_RING_KERNEL);;

the_interface := mf_heckemodp_saved_interface;;
