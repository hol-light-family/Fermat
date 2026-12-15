(* Pruned for this repository: 6 of the 65 theorems of this file are kept.   *)

needs "FLT/mf_eisconst.ml";;
let mf_eisbasis_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Every Dirichlet character is induced by a primitive character.            *)
(* ------------------------------------------------------------------------- *)

let CHARACTER_LIFT_COPRIME = prove
 (`!M u a. ~(M = 0) /\ ~(u = 0) /\ coprime(a,u)
           ==> ?b. (b == a) (mod u) /\ coprime(b,M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&a:int`; `&u:int`; `M:num`] PRIME_IN_RESIDUE_CLASS) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; GSYM num_coprime; GSYM num_congruent] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PRIME_GT_COPRIME THEN ASM_REWRITE_TAC[]);;

let CONDUCTOR_WELLDEF = prove
 (`!M alpha u b b'.
        dirichlet_character M alpha /\ u divides M /\
        (!a. coprime(a,M) /\ (a == 1) (mod u) ==> alpha a = Cx(&1)) /\
        coprime(b,M) /\ coprime(b',M) /\ (b == b') (mod u)
        ==> alpha b = alpha b'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:num`; `1`; `M:num`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:num`) THEN
  SUBGOAL_THEN `(alpha:num->complex)(b' * c) = Cx(&1)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`coprime(b':num,M)`; `(b * c:num == 1) (mod M)`; `(b:num == b') (mod u)`;
      `(u:num) divides M`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `(alpha:num->complex)(b * b' * c)` THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID];
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(b * c:num == 1) (mod M)` THEN CONV_TAC NUMBER_RULE]);;

let CONDUCTOR_CHAR = prove
 (`!M alpha u.
        ~(M = 0) /\ dirichlet_character M alpha /\ u divides M /\
        (!a. coprime(a,M) /\ (a == 1) (mod u) ==> alpha a = Cx(&1))
        ==> (!a b. coprime(b,M) /\ (b == a) (mod u)
                   ==> (\a. if coprime(a,u)
                            then alpha(@b. (b == a) (mod u) /\ coprime(b,M))
                            else Cx(&0)) a = alpha b) /\
            dirichlet_character u
              (\a. if coprime(a,u)
                   then alpha(@b. (b == a) (mod u) /\ coprime(b,M))
                   else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(u = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  ABBREV_TAC
   `chr = \a. if coprime(a,u)
              then (alpha:num->complex)(@b. (b == a) (mod u) /\ coprime(b,M))
              else Cx(&0)` THEN
  SUBGOAL_THEN
   `!a b. coprime(b:num,M) /\ (b == a) (mod u)
          ==> chr a = (alpha:num->complex) b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "chr" THEN
    SUBGOAL_THEN `coprime(a:num,u)` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`coprime(b:num,M)`; `(b:num == a) (mod u)`; `(u:num) divides M`] THEN
      CONV_TAC NUMBER_RULE;
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(SPECL [`M:num`; `u:num`; `a:num`] CHARACTER_LIFT_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    ABBREV_TAC `b0 = @b. (b == a) (mod u) /\ coprime(b,M)` THEN STRIP_TAC THEN
    MATCH_MP_TAC CONDUCTOR_WELLDEF THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `u:num`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(b0:num == a) (mod u)`; `(b:num == a) (mod u)`] THEN
    CONV_TAC NUMBER_RULE;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `!a. ~coprime(a:num,u) ==> chr a = Cx(&0)` ASSUME_TAC THENL
   [EXPAND_TAC "chr" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. coprime(a:num,u) ==> ?b. coprime(b,M) /\ (b == a) (mod u)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `u:num`; `a:num`] CHARACTER_LIFT_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[dirichlet_character] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN ASM_CASES_TAC `coprime(n,u)` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(alpha:num->complex) b` THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
      MATCH_MP_TAC(ASSUME
       `!a b. coprime(b:num,M) /\ (b == a) (mod u)
              ==> chr a = (alpha:num->complex) b`) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(b:num == n) (mod u)` THEN CONV_TAC NUMBER_RULE;
      SUBGOAL_THEN `~coprime(n + u,u)` ASSUME_TAC THENL
       [UNDISCH_TAC `~coprime(n:num,u)` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
        CONV_TAC NUMBER_RULE;
        ASM_SIMP_TAC[]]];
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `coprime(n,u)` THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `chr(n:num) = (alpha:num->complex) b` SUBST1_TAC THENL
     [MATCH_MP_TAC(ASSUME
       `!a b. coprime(b:num,M) /\ (b == a) (mod u)
              ==> chr a = (alpha:num->complex) b`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `alpha:num->complex`; `b:num`]
      DIRICHLET_CHARACTER_EQ_0) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN
    ASM_CASES_TAC `coprime(m * n,u)` THENL
     [SUBGOAL_THEN `coprime(m,u) /\ coprime(n,u)` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `coprime(m * n:num,u)` THEN CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      MP_TAC(MATCH_MP (ASSUME
       `!a. coprime(a:num,u) ==> ?b. coprime(b,M) /\ (b == a) (mod u)`)
       (ASSUME `coprime(m:num,u)`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `bm:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(MATCH_MP (ASSUME
       `!a. coprime(a:num,u) ==> ?b. coprime(b,M) /\ (b == a) (mod u)`)
       (ASSUME `coprime(n:num,u)`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `bn:num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `chr(m:num) = (alpha:num->complex) bm /\ chr(n:num) = alpha bn /\
        chr(m * n) = alpha(bm * bn)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN MATCH_MP_TAC(ASSUME
         `!a b. coprime(b:num,M) /\ (b == a) (mod u)
                ==> chr a = (alpha:num->complex) b`) THEN
        ASM_REWRITE_TAC[] THEN
        MAP_EVERY UNDISCH_TAC
         [`coprime(bm:num,M)`; `coprime(bn:num,M)`; `(bm:num == m) (mod u)`;
          `(bn:num == n) (mod u)`] THEN
        CONV_TAC NUMBER_RULE;
        ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_MUL THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~coprime(m,u) \/ ~coprime(n,u)` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `~coprime(m * n:num,u)` THEN
        REWRITE_TAC[GSYM DE_MORGAN_THM; CONTRAPOS_THM] THEN
        CONV_TAC NUMBER_RULE;
        ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
        ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]]]);;

let CHARACTER_PRIMITIVE_INDUCED = prove
 (`!M alpha.
        ~(M = 0) /\ dirichlet_character M alpha
        ==> ?u chr. u divides M /\ primchar u chr /\
                    !a. alpha a = if coprime(a,M) then chr a else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `\d. d divides M /\
        (!a. coprime(a,M) /\ (a == 1) (mod d) ==> alpha a = Cx(&1))`
   num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a <=> b) ==> c`) THEN CONJ_TAC THENL
   [EXISTS_TAC `M:num` THEN REWRITE_TAC[DIVIDES_REFL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(alpha:num->complex) 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]];
    DISCH_THEN(X_CHOOSE_THEN `u:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL [`M:num`; `alpha:num->complex`; `u:num`] CONDUCTOR_CHAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `chr = \a. if coprime(a,u)
              then (alpha:num->complex)(@b. (b == a) (mod u) /\ coprime(b,M))
              else Cx(&0)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!a. coprime(a,M) ==> chr a = (alpha:num->complex) a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u:num`; `chr:num->complex`] THEN
  ASM_REWRITE_TAC[primchar] THEN CONJ_TAC THENL
   [X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:num` o check
      (fun th -> is_forall(concl th) &&
                 is_imp(snd(dest_forall(concl th))) &&
                 is_neg(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `d divides M` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`coprime(a:num,M)`; `(u:num) divides M`] THEN
      CONV_TAC NUMBER_RULE;
      ASM_MESON_TAC[]];
    X_GEN_TAC `a:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_0]]);;

let primind = new_definition
 `primind M (alpha:num->complex) =
    @p. FST p divides M /\ primchar (FST p) (SND p) /\
        !a. alpha a = if coprime(a,M) then SND p a else Cx(&0)`;;

let ROOTU_POW_EQ_1 = prove
 (`!r j. ~(r = 0) /\ rootu r pow j = Cx(&1) ==> r divides j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:num`; `j:num`] ROOTU_SUM) THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
  ASM_REWRITE_TAC[COMPLEX_POW_ONE] THEN
  SIMP_TAC[VSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RID; CX_INJ; REAL_OF_NUM_EQ] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Moebius reduction to primitive characters, and the divisor sums of the    *)
(* resulting products.                                                       *)
(* ------------------------------------------------------------------------- *)

let dmul = new_definition
 `dmul G (chr:num->complex) m = if G divides m then chr(m DIV G) else Cx(&0)`;;

let ju = define
 `ju N ((g1:num,a1:num->complex),(g2:num,a2:num->complex),
        (c1:num,c2:num)) = FST(primind (N DIV g1) a1)`;;

let QNOME_1_POW = prove
 (`!N z. ~(N = 0) ==> nome (&1) z = nome (&N) z pow N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N] THEN
  AP_TERM_TAC THEN UNDISCH_TAC `~(N = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

the_interface := mf_eisbasis_saved_interface;;
