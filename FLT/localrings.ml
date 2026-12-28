(* Pruned for this repository: 6 of the 97 theorems of this file are kept.   *)

needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "ANT/integral_primes.ml";;
needs "Library/hol_light_compat.ml";;
needs "ANT/integral_primes_compat.ml";;

(* ------------------------------------------------------------------------- *)
(* DVRs from the associated primes of a principal ideal in an integrally     *)
(* closed Noetherian domain: m = (x : b) makes m invertible.                 *)
(* A prime p has height 1 when the localization at p is a DVR:               *)
(* PRIME_HEIGHT_EQ_1_OF_DVR_LOCALIZATION.                                    *)
(* Hence a prime associated to r/(x), x nonzero, in an integrally closed     *)
(* Noetherian domain has height 1: PRIME_HEIGHT_EQ_1_ASSOCIATED_PRIME.       *)
(* ------------------------------------------------------------------------- *)

let LOCAL_COLON_IDEAL_DVR = prove
 (`!(r:A ring) m x b.
        integrally_closed r /\ noetherian_ring r /\ local_ring r /\
        maximal_ideal r m /\ x IN ring_carrier r /\ ~(x = ring_0 r) /\
        b IN ring_carrier r /\
        m = {a | a IN ring_carrier r /\
                 ring_mul r a b IN ideal_generated r {x}}
        ==> DVR r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [integrally_closed]) THEN
  SUBGOAL_THEN
   `(!a:A. a IN m
           ==> a IN ring_carrier r /\
               ?c. c IN ring_carrier r /\ ring_mul r a b = ring_mul r x c) /\
    (!a c:A. a IN ring_carrier r /\ c IN ring_carrier r /\
             ring_mul r a b = ring_mul r x c
             ==> a IN m)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `m:A->bool`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides; RING_MUL] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `m:A->bool`)) THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool) /\ ~(ring_1 r IN m)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN m ==> a IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  (* x lies in m; b is not a multiple of x, in particular b <> 0 *)
  SUBGOAL_THEN `(x:A) IN m` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      try is_forall(concl th) &&
          can (find_term (fun u -> u = `b:A`)) (concl th) &&
          is_imp(snd(strip_forall(concl th))) &&
          rand(snd(strip_forall(concl th))) = `(a:A) IN m`
      with Failure _ -> false)) THEN
    EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(?c:A. c IN ring_carrier r /\ b = ring_mul r x c)`
  ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~(ring_1 r IN (m:A->bool))` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      try is_forall(concl th) &&
          can (find_term (fun u -> u = `b:A`)) (concl th) &&
          is_imp(snd(strip_forall(concl th))) &&
          rand(snd(strip_forall(concl th))) = `(a:A) IN m`
      with Failure _ -> false)) THEN
    EXISTS_TAC `c:A` THEN ASM_SIMP_TAC[RING_1; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b:A = ring_0 r)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(?c:A. c IN ring_carrier r /\ b = ring_mul r x c)` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `ring_0 r:A` THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_RZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!a:A. a IN m ==> ?c. c IN m /\ ring_mul r a b = ring_mul r x c` THENL
   [(* b m SUBSET x m makes b / x integral, so x divides b *)
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `x:A`; `b:A`]
      INTEGRALLY_CLOSED_DIVIDES_IDEAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[noetherian_ring];
        DISCH_TAC THEN UNDISCH_TAC `(x:A) IN m` THEN ASM_REWRITE_TAC[IN_SING];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC o
          C MATCH_MP (ASSUME `(a:A) IN m`) o check (fun th ->
            try is_forall(concl th) &&
                is_exists(rand(snd(strip_forall(concl th)))) &&
                can (find_term (fun u -> u = `m:A->bool`))
                    (rand(snd(strip_forall(concl th))))
            with Failure _ -> false)) THEN
        EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_SIMP_TAC[]];
      REWRITE_TAC[ring_divides] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  (* otherwise some a0 b = x c0 with c0 a unit, and m = (a0) *)
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP; NOT_EXISTS_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a0:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?c0:A. c0 IN ring_carrier r /\ ring_mul r a0 b = ring_mul r x c0`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((c0:A) IN m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r (c0:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `\s. (c0:A) IN s`) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a0:A = ring_0 r)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul r x (c0:A) = ring_0 r` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_mul r a0 b = ring_mul r x (c0:A)`)) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN DISCH_TAC THEN
      UNDISCH_TAC `ring_unit r (c0:A)` THEN ASM_REWRITE_TAC[RING_UNIT_0] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ideal_generated r {a0:A} = m` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(a:A) IN ring_carrier r /\
      ?c. c IN ring_carrier r /\ ring_mul r a b = ring_mul r x c`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
    EXISTS_TAC `ring_mul r c (ring_inv r c0):A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    SUBGOAL_THEN `ring_mul r a c0:A = ring_mul r a0 c` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPEC `r:A ring` INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
      EXISTS_TAC `b:A` THEN ASM_SIMP_TAC[RING_MUL] THEN
      MP_TAC(end_itlist CONJ (map ASSUME
       [`ring_mul r a0 b = ring_mul r x (c0:A)`;
        `ring_mul r a b = ring_mul r x (c:A)`;
        `(a:A) IN ring_carrier r`; `(a0:A) IN ring_carrier r`;
        `(b:A) IN ring_carrier r`; `(c:A) IN ring_carrier r`;
        `(c0:A) IN ring_carrier r`; `(x:A) IN ring_carrier r`])) THEN
      CONV_TAC RING_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv r c0 IN ring_carrier r /\
      ring_mul r c0 (ring_inv r c0):A = ring_1 r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
    MP_TAC(end_itlist CONJ (map ASSUME
     [`ring_mul r c0 (ring_inv r c0):A = ring_1 r`;
      `ring_mul r a c0:A = ring_mul r a0 c`;
      `ring_inv r (c0:A) IN ring_carrier r`;
      `(a:A) IN ring_carrier r`; `(a0:A) IN ring_carrier r`;
      `(c:A) IN ring_carrier r`; `(c0:A) IN ring_carrier r`])) THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC PRINCIPAL_MAXIMAL_IDEAL_IMP_DVR THEN
  EXISTS_TAC `a0:A` THEN ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0]);;

let DVR_LOCALIZATION_ASSOCIATED_PRIME = prove
 (`!(r:A ring) p x.
        integrally_closed r /\ noetherian_ring r /\ prime_ideal r p /\
        x IN ring_carrier r /\ ~(x = ring_0 r) /\
        p IN associated_primes r
              (quotient_module (ring_module r) (ideal_generated r {x}))
        ==> DVR(ring_localization r (ring_carrier r DIFF p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [integrally_closed]) THEN
  (* p is the annihilator of the class of some b in r/(x) *)
  SUBGOAL_THEN
   `?b:A. b IN ring_carrier r /\
          p = {a | a IN ring_carrier r /\
                   ring_mul r a b IN ideal_generated r {x}}`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_ASSOCIATED_PRIMES] o
      check (fun th -> try fst(dest_const(fst(strip_comb(rand(concl th))))) =
                           "associated_primes" with Failure _ -> false)) THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {x:A}`]
      QUOTIENT_RING_MODULE_CLAUSES) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    REWRITE_TAC[EXISTS_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ELEMENT_ANNIHILATOR_QUOTIENT_RING THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r
          ==> (a IN p <=>
               ?c. c IN ring_carrier r /\ ring_mul r a b = ring_mul r x c)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `p:A->bool`)) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; IN_IDEAL_GENERATED_SING_EQ; ring_divides;
                 RING_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `p:A->bool`)) THEN
  SUBGOAL_THEN `ring_0 r IN (p:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_0 THEN MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_multsys r (ring_carrier r DIFF (p:A->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_1 r IN (p:A->bool)) /\
    (!w t:A. w IN ring_carrier r /\ t IN ring_carrier r /\
             ring_mul r w t IN p ==> w IN p \/ t IN p) /\
    (!u:A. u IN p ==> u IN ring_carrier r) /\
    p INTER (ring_carrier r DIFF p) = {}`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [prime_ideal]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [PROPER_IDEAL]) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC LOCAL_COLON_IDEAL_DVR THEN
  MAP_EVERY EXISTS_TAC
   [`{ring_localequiv r (ring_carrier r DIFF p) (a,u) | a,u |
      (a:A) IN p /\ u IN ring_carrier r DIFF p}`;
    `ring_fractionate r (ring_carrier r DIFF p) (x:A)`;
    `ring_fractionate r (ring_carrier r DIFF p) (b:A)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRALLY_CLOSED_LOCALIZATION THEN
    ASM_REWRITE_TAC[IN_DIFF];
    MATCH_MP_TAC NOETHERIAN_RING_LOCALIZATION THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LOCAL_RING_LOCALIZATION THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`r:A ring`; `p:A->bool`;
      `{ring_localequiv r (ring_carrier r DIFF p) (a,u) | a,u |
        (a:A) IN p /\ u IN ring_carrier r DIFF p}`]
     MAXIMAL_IDEAL_LOCALIZATION_AT_PRIME) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_FRACTIONATE_IN_CARRIER THEN ASM_REWRITE_TAC[];
    (* x / 1 is not zero *)
    REWRITE_TAC[ring_fractionate] THEN ASM_SIMP_TAC[RING_LOCALIZATION_0] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (p:A->bool)`; `x:A`;
                   `ring_1 r:A`; `ring_0 r:A`; `ring_1 r:A`]
      RING_LOCALEQUIV_EQUIV) THEN
    ASM_REWRITE_TAC[RING_0; RING_1; IN_DIFF] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_LOCALEQUIV; RING_0; RING_1; IN_DIFF; RING_MUL_RID;
                 RING_MUL_LZERO; RING_SUB_RZERO] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `u:A` THEN
    REWRITE_TAC[TAUT `~((a /\ ~b) /\ c) <=> a /\ c ==> b`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `u:A`; `x:A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_FRACTIONATE_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the colon ideal: y (b/1) is a multiple of x/1 iff y lies in p r_p *)
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:A#A->bool` THEN
  GEN_REWRITE_TAC RAND_CONV [IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `(y:A#A->bool) IN
    ring_carrier (ring_localization r (ring_carrier r DIFF p))`
  THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC
     `~((y:A#A->bool) IN
        ring_carrier (ring_localization r (ring_carrier r DIFF p)))` THEN
    REWRITE_TAC[CONTRAPOS_THM; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_LOCALEQUIV_IN_CARRIER THEN
    ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `?u s:A. u IN ring_carrier r /\ s IN ring_carrier r DIFF p /\
            y = ring_localequiv r (ring_carrier r DIFF p) (u,s)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(y:A#A->bool) IN
      ring_carrier (ring_localization r (ring_carrier r DIFF p))` THEN
    ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `y:A#A->bool`)) THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_IN_LOCALIZED_IDEAL] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_FRACTIONATE_IN_CARRIER;
               ring_divides; RING_LOCALEQUIV_IN_CARRIER] THEN
  REWRITE_TAC[ring_fractionate] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_DIFF] o check (fun th ->
    concl th = `(s:A) IN ring_carrier r DIFF p`)) THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_MUL; RING_1; IN_DIFF; RING_MUL_RID;
               RING_LOCALEQUIV_IN_CARRIER; RING_MUL] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_localequiv r (ring_carrier r DIFF p) (c:A,s)` THEN
    ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; RING_LOCALIZATION_MUL; RING_1;
                 IN_DIFF; RING_MUL_LID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A#A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?v t:A. v IN ring_carrier r /\ t IN ring_carrier r DIFF p /\
            z = ring_localequiv r (ring_carrier r DIFF p) (v,t)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:A#A->bool) IN
      ring_carrier (ring_localization r (ring_carrier r DIFF p))` THEN
    ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `z:A#A->bool`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_DIFF] o check (fun th ->
    concl th = `(t:A) IN ring_carrier r DIFF p`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && can (find_term (fun u -> u = `v:A`)) (concl th))) THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_MUL; RING_1; IN_DIFF; RING_MUL_LID] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (p:A->bool)`;
                 `ring_mul r u b:A`; `s:A`; `ring_mul r x v:A`; `t:A`]
    RING_LOCALEQUIV_EQUIV) THEN
  ASM_SIMP_TAC[RING_MUL; IN_DIFF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV; RING_MUL; IN_DIFF] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_mul r (ring_mul r w (ring_mul r t u)) b =
    ring_mul r x (ring_mul r w (ring_mul r v s)):A`
  ASSUME_TAC THENL
   [MP_TAC(end_itlist CONJ (map ASSUME
     [`ring_mul r w
        (ring_sub r (ring_mul r (ring_mul r u b) t)
                    (ring_mul r (ring_mul r x v) s)) = ring_0 r:A`;
      `(w:A) IN ring_carrier r`; `(t:A) IN ring_carrier r`;
      `(u:A) IN ring_carrier r`; `(b:A) IN ring_carrier r`;
      `(x:A) IN ring_carrier r`; `(v:A) IN ring_carrier r`;
      `(s:A) IN ring_carrier r`])) THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r t u:A IN ring_carrier r /\
    ring_mul r w (ring_mul r t u):A IN ring_carrier r /\
    ring_mul r w (ring_mul r v s):A IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul r w (ring_mul r t u):A IN p` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o C MATCH_MP
      (ASSUME `ring_mul r w (ring_mul r t u):A IN ring_carrier r`) o
      check (fun th -> try is_forall(concl th) &&
                           is_iff(rand(snd(strip_forall(concl th))))
                       with Failure _ -> false)) THEN
    DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `ring_mul r w (ring_mul r v s):A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN p` ASSUME_TAC THENL
   [SUBGOAL_THEN `(w:A) IN p \/ ring_mul r t u IN p` MP_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        try length(fst(strip_forall(concl th))) = 2 &&
            is_disj(rand(snd(strip_forall(concl th))))
        with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    SUBGOAL_THEN `(t:A) IN p \/ u IN p` MP_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        try length(fst(strip_forall(concl th))) = 2 &&
            is_disj(rand(snd(strip_forall(concl th))))
        with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(u:A) IN ring_carrier r`) o
    check (fun th -> try is_forall(concl th) &&
                         is_iff(rand(snd(strip_forall(concl th))))
                     with Failure _ -> false)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC);;

let PRIME_HEIGHT_EQ_1_OF_DVR_LOCALIZATION = prove
 (`!r p:A->bool.
        prime_ideal r p /\ DVR(ring_localization r (ring_carrier r DIFF p))
        ==> finite_prime_height r p /\ prime_height r p = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PRIME_HEIGHT_LOCALIZATION th]) THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [DVR_EQ_INTEGRALLY_CLOSED_KRULL_DIM_1]) THEN
  SIMP_TAC[FINITE_KRULL_DIM_NOETHERIAN_LOCAL]);;

let PRIME_HEIGHT_EQ_1_ASSOCIATED_PRIME = prove
 (`!(r:A ring) p x.
        integrally_closed r /\ noetherian_ring r /\ prime_ideal r p /\
        x IN ring_carrier r /\ ~(x = ring_0 r) /\
        p IN associated_primes r
              (quotient_module (ring_module r) (ideal_generated r {x}))
        ==> finite_prime_height r p /\ prime_height r p = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC PRIME_HEIGHT_EQ_1_OF_DVR_LOCALIZATION THEN
  ASM_MESON_TAC[DVR_LOCALIZATION_ASSOCIATED_PRIME]);;

let FINITE_ALGEBRA_LOCAL_IMAGE_MAXIMAL_SUBSET = prove
 (`!(r:A ring) (t:B ring) (j:A->B) m mt.
        local_ring r /\ maximal_ideal r m /\ finite_algebra (r,t) j /\
        maximal_ideal t mt
        ==> IMAGE j m SUBSET mt`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
  REWRITE_TAC[integral_extension] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:B ring`; `j:A->B`; `mt:B->bool`]
    INTEGRAL_EXTENSION_MAXIMAL_IDEAL_OLD) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `{x | x IN ring_carrier r /\ (j:A->B) x IN mt} = m` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring]) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Factoriality of Noetherian local domains: if r/(t) is a PID then r is a   *)
(* UFD, by Kaplansky's criterion and Nakayama's lemma.                       *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RING_UFD_OF_PID_QUOTIENT = prove
 (`!r (t:A).
        integral_domain r /\ noetherian_ring r /\ local_ring r /\
        t IN ring_carrier r /\
        PID (quotient_ring r (ideal_generated r {t}))
        ==> UFD r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (ideal_generated r {t:A})` ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal r (ideal_generated r {t:A})` ASSUME_TAC THENL
   [ASM_MESON_TAC[PID; INTEGRAL_DOMAIN_QUOTIENT_RING]; ALL_TAC] THEN
  ASM_REWRITE_TAC[UFD] THEN X_GEN_TAC `j:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  ASM_CASES_TAC `(t:A) IN j /\ ~(t = ring_0 r)` THENL
   [EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[RING_PRIME_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (quotient_ring r (ideal_generated r {t:A}))
               (IMAGE (ring_coset r (ideal_generated r {t})) j)`
  MP_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [PID]) THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[principal_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gen"))) THEN
  SUBGOAL_THEN `(a:A->bool) IN IMAGE (ring_coset r (ideal_generated r {t})) j`
  MP_TAC THENL
   [USE_THEN "gen" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `(f:A) IN ring_carrier r` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (MATCH_MP RING_IDEAL_IMP_SUBSET
       (ASSUME `ring_ideal r (j:A->bool)`))) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN `j = ideal_generated r {f:A}` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET]] THEN
    MATCH_MP_TAC NAKAYAMA_LEMMA_LOCAL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `ideal_generated r {t:A}`] THEN
    ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL; RING_IDEAL_IDEAL_GENERATED] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[noetherian_ring]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; ring_setadd; IN_ELIM_THM] THEN
    X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:A) IN ring_carrier r` ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (MATCH_MP RING_IDEAL_IMP_SUBSET
       (ASSUME `ring_ideal r (j:A->bool)`))) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?c:A. c IN ring_carrier r /\
            ring_coset r (ideal_generated r {t}) g =
            ring_coset r (ideal_generated r {t}) (ring_mul r f c)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_coset r (ideal_generated r {t}) (f:A) IN
        ring_carrier (quotient_ring r (ideal_generated r {t}))`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_coset r (ideal_generated r {t}) (g:A) IN
        IMAGE (ring_coset r (ideal_generated r {t})) j`
      MP_TAC THENL [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
      USE_THEN "gen" (fun th -> REWRITE_TAC[SYM th]) THEN
      SIMP_TAC[IDEAL_GENERATED_SING; ASSUME
       `ring_coset r (ideal_generated r {t}) (f:A) IN
        ring_carrier (quotient_ring r (ideal_generated r {t}))`] THEN
      REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN
      SIMP_TAC[QUOTIENT_RING_CARRIER;
               ASSUME `ring_ideal r (ideal_generated r {t:A})`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:A->bool` MP_TAC o last o CONJUNCTS) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)
        ASSUME_TAC) THEN
      EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub r g (ring_mul r f c) IN ideal_generated r {t:A}`
    MP_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {t:A}`; `g:A`;
                     `ring_mul r f c:A`] RING_COSET_EQ) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[IN_ELIM_THM; ring_divides] o
      SIMP_RULE[IDEAL_GENERATED_SING; ASSUME `(t:A) IN ring_carrier r`]) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
    SUBGOAL_THEN
     `?e:A. e IN j /\ ring_sub r g (ring_mul r f c) = ring_mul r t e`
    STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `t:A = ring_0 r` THENL
       [EXISTS_TAC `ring_0 r:A` THEN ASM_SIMP_TAC[IN_RING_IDEAL_0] THEN
        UNDISCH_TAC `ring_sub r g (ring_mul r f c) = ring_mul r t (d:A)` THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_0];
        EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `ring_mul r t (d:A) IN j` ASSUME_TAC THENL
         [UNDISCH_TAC `ring_sub r g (ring_mul r f c) = ring_mul r t (d:A)` THEN
          DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
          ASM_SIMP_TAC[IN_RING_IDEAL_RMUL];
          MP_TAC(CONJUNCT2(GEN_REWRITE_RULE I [prime_ideal]
            (ASSUME `prime_ideal r (j:A->bool)`))) THEN
          DISCH_THEN(MP_TAC o SPECL [`t:A`; `d:A`]) THEN
          ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `~((t:A) IN j /\ ~(t = ring_0 r))` THEN
          ASM_REWRITE_TAC[] THEN MESON_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:A) IN ring_carrier r` ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (MATCH_MP RING_IDEAL_IMP_SUBSET
       (ASSUME `ring_ideal r (j:A->bool)`))) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ring_mul r f c:A`; `ring_mul r t e:A`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_INC_GEN;
                   IN_SING];
      MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_INC_GEN; IN_SING];
      UNDISCH_TAC `ring_sub r g (ring_mul r f c) = ring_mul r t (e:A)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN RING_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `f:A` THEN
  ASM_SIMP_TAC[RING_PRIME_IDEAL; IDEAL_GENERATED_INC_GEN; IN_SING] THEN
  DISCH_TAC THEN UNDISCH_TAC `~(ideal_generated r {f:A} = {ring_0 r})` THEN
  ASM_REWRITE_TAC[IDEAL_GENERATED_0]);;
