(* Pruned for this repository: 3 of the 26 theorems of this file are kept.   *)

needs "FLT/mf_eischar.ml";;
let mf_eisspace_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

let ZCHAR_DIVISOR = prove
 (`!N u chr d.
        ~(N = 0) /\ ~(u = 0) /\ u divides N /\ dirichlet_character u chr
        ==> chr(num_of_int(d rem &N)) = chr (num_of_int (d rem &u))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&(num_of_int(d rem &N)) = d rem &N` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:int`; `&N:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `u divides N` THEN REWRITE_TAC[num_divides] THEN
  CONV_TAC INTEGER_RULE);;

let PRIME_GT_COPRIME = prove
 (`!p N. prime p /\ N < p /\ ~(N = 0) ==> coprime(p,N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `p:num`] PRIME_COPRIME_STRONG) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~a ==> a \/ b ==> b`) THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC);;

let DIRICHLET_CHARACTER_LIFT = prove
 (`!N v xi.
        ~(N = 0) /\ v divides N /\ dirichlet_character v xi
        ==> dirichlet_character N
              (\a. if coprime(a,N) then xi a else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dirichlet_character] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `coprime(n + N,N) <=> coprime(n,N)` SUBST1_TAC THENL
     [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `v:num` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `v divides N` THEN
    CONV_TAC NUMBER_RULE;
    X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `coprime(n,v)` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`v divides N`; `coprime(n,N)`] THEN
      CONV_TAC NUMBER_RULE;
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0]];
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN REWRITE_TAC[COPRIME_LMUL] THEN
    ASM_CASES_TAC `coprime(m,N)` THEN ASM_CASES_TAC `coprime(n,N)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL]]);;
the_interface := mf_eisspace_saved_interface;;
