(* Pruned for this repository: 1 of the 59 theorems of this file is kept.    *)

needs "FLT/mf_heckeintegral.ml";;
needs "FLT/mf_zetaeven.ml";;
needs "FLT/modcurve_starbank.ml";;
let mf_modpforms_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

let MODULAR_FORM_GAMMA0_ZQEXP_CONG_ONE =
  let bern = prove
   (`!p. prime p /\ 5 <= p /\
         (?b c. ~(p divides b) /\ integer c /\
                &b * (&p * bernoulli (p - 1) (&0) + &1) = &p * c)
         ==> ?alpha beta:int.
               (&p:int) divides (alpha - &1) /\ (&p:int) divides beta /\
               real_of_int alpha * --(&2 * &(p - 1)) / bernoulli (p - 1) (&0) =
               real_of_int beta`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONJUNCT2 int_tybij]) THEN
    ABBREV_TAC `ci = int_of_real c` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `~(bernoulli (p - 1) (&0) = &0)` ASSUME_TAC THENL
     [DISCH_THEN(fun th -> UNDISCH_TAC
        `&b * (&p * bernoulli (p - 1) (&0) + &1) = &p * real_of_int ci` THEN
        REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID; REAL_MUL_RID] THEN
      REWRITE_TAC[GSYM int_of_num_th; GSYM int_mul_th; GSYM int_eq] THEN
      DISCH_TAC THEN UNDISCH_TAC `~((p:num) divides b)` THEN
      REWRITE_TAC[num_divides] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `coprime(&p * ci - &b:int,&p)` MP_TAC THENL
     [SUBGOAL_THEN `coprime(&p:int,&b)` MP_TAC THENL
       [REWRITE_TAC[GSYM num_coprime] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
        CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `&1:int` o MATCH_MP INT_CONG_SOLVE) THEN
    DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN
    EXISTS_TAC `(&p * ci - &b) * e:int` THEN
    EXISTS_TAC `--(&2 * (&p - &1)) * &p * &b * e:int` THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `((&p * ci - &b) * e == &1:int) (mod &p)` THEN
      CONV_TAC INTEGER_RULE;
      CONV_TAC INTEGER_RULE;
      REWRITE_TAC[int_mul_th; int_sub_th; int_neg_th; int_of_num_th] THEN
      ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; ARITH_RULE `5 <= p ==> 1 <= p`] THEN
      UNDISCH_TAC `~(bernoulli (p - 1) (&0) = &0)` THEN
      UNDISCH_TAC
        `&b * (&p * bernoulli (p - 1) (&0) + &1) = &p * real_of_int ci` THEN
      CONV_TAC REAL_FIELD]) in
  prove
   (`!p N. prime p /\ 5 <= p /\ ~(N = 0)
          ==> ?A b. modular_form (p - 1) (congruence_subgroup_0 N) A /\
                    (!n. qcoefficient (&1) A n = Cx(real_of_int(b n))) /\
                    (&p:int) divides b 0 - &1 /\
                    (!n. 0 < n ==> (&p:int) divides b n)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `p:num` bern) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC BERNOULLI_PRED_PRIME_CONG THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `alpha:int` (X_CHOOSE_THEN `beta:int`
        STRIP_ASSUME_TAC))] THEN
    SUBGOAL_THEN `4 <= p - 1 /\ EVEN(p - 1)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_ODD) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `ODD p` THEN
      SIMP_TAC[ODD_EXISTS; EVEN_EXISTS; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `m:num` THEN DISCH_THEN SUBST1_TAC THEN
      EXISTS_TAC `m:num` THEN ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `\z. Cx(real_of_int alpha) * eisenstein_e (p - 1) z` THEN
    EXISTS_TAC `\n. if n = 0 then alpha
                    else beta * &(divisor_sum ((p - 1) - 1) n):int` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_CMUL THEN
      MATCH_MP_TAC MODULAR_FORM_SL2Z_GAMMA0 THEN
      ASM_SIMP_TAC[ETA_AX; EISNORM_MODULAR_FORM];
      X_GEN_TAC `n:num` THEN
      ASM_SIMP_TAC[QCOEFF_CMUL_EISNORM; EISNCOEFF_BERNOULLI] THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID] THEN
      REWRITE_TAC[GSYM CX_MUL; CX_INJ; int_mul_th; int_of_num_th] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING;
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[INT_DIVIDES_RMUL; ARITH_RULE `0 < n ==> ~(n = 0)`]]);;

the_interface := mf_modpforms_saved_interface;;
