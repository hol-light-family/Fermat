(* Pruned for this repository: 7 of the 32 theorems of this file are kept.   *)

needs "ANT/valuation_rank_one.ml";;
needs "Algebra/dimension.ml";;
needs "Library/finite_fields.ml";;
needs "FLT/valuationext.ml";;

(* ------------------------------------------------------------------------- *)
(* The residue characteristic.                                               *)
(* ------------------------------------------------------------------------- *)

(* Q-bar is Galois over Q.                                                   *)
let ALGEBRAIC_CLOSURE_CHAR_0_GALOIS = prove
 (`!k:A ring.
        ring_char k = 0 /\ algebraically_closed_field k /\
        algebraic_extension(subfield_generated k {},k) I
        ==> galois_extension(subfield_generated k {},k) I`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[galois_extension] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED]]);;

(* If m contains no nonzero integer, the prime subfield lies in v and an     *)
(* algebraic k has no proper valuation subring above it.                     *)
let ALGEBRAIC_VALUATION_SUBRING_EQ_CARRIER = prove
 (`!(k:A ring) v m.
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> n = &0)
        ==> v = ring_carrier k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  MATCH_MP_TAC VALUATION_SUBRING_ALGEBRAIC_EQ_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
  ASM_REWRITE_TAC[I_THM] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{c:A}`; `\x:A. x`]
    PRIME_SUBFIELD_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `e:int`))) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `a = ring_of_int k d:A` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ ~(a IN m)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(ring_0 k:A IN m)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (a:A) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_inv k a:A`]
      VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
    ASM_SIMP_TAC[RING_INV; RING_INV_INV; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `c = ring_mul k (ring_inv k a) (ring_of_int k e:A)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_of_int k e:A`)) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID];
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_INT]]);;


(* ------------------------------------------------------------------------- *)
(* Divisibility and the prime ideals.                                        *)
(* ------------------------------------------------------------------------- *)

let ALGEBRAIC_VALUATION_SUBRING_DIVIDES_POW = prove
 (`!(k:A ring) v m x y.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ ~(x = ring_0 k) /\ y IN m /\ ~(y = ring_0 k)
        ==> ?n. ring_divides (subring_generated k v) x (ring_pow k y n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(y:A) IN v /\ ~(ring_inv k y IN v)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(y:A) IN m` THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_CHAR_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 DISJ_CASES_TAC
    ASSUME_TAC)) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_EQ_CARRIER) THEN
    ASM_REWRITE_TAC[INTEGER_RULE `!x:int. &0 divides x <=> x = &0`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[RING_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    ALGEBRAIC_VALUATION_SUBRING_RANK_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "ball")
      (K ALL_TAC))))) THEN
  SUBGOAL_THEN `(w:A->real)(ring_1 k) = &0` ASSUME_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL [`ring_1 k:A`; `ring_1 k:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1 k:A`] RING_MUL_LID) THEN
    REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN ring_carrier k /\ ~(z = ring_0 k)
          ==> (w:A->real)(ring_inv k z) = --(w z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mul" (MP_TAC o SPECL [`z:A`; `ring_inv k z:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (w:A->real)(ring_pow k y n) = &n * w y` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow; REAL_MUL_LZERO] THEN
    USE_THEN "mul" (MP_TAC o SPECL [`y:A`; `ring_pow k y n:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (w:A->real) y` ASSUME_TAC THENL
   [USE_THEN "ball" (MP_TAC o SPEC `ring_inv k y:A`) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `(w:A->real) x` o MATCH_MP REAL_ARCH) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ring_divides; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SIMP_TAC[IN_SUBRING_POW] THEN
  EXISTS_TAC `ring_mul k (ring_inv k x) (ring_pow k y n):A` THEN
  SUBGOAL_THEN `~(ring_pow k y n:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0]; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "ball" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
      snd)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV; FIELD_MUL_EQ_0;
                 FIELD_INV_EQ_0] THEN
    UNDISCH_TAC `(w:A->real) x < &n * w y` THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_INV; FIELD_MUL_RINV;
                 RING_MUL_LID]]);;

let ALGEBRAIC_VALUATION_SUBRING_ARCHIMEDEAN = prove
 (`!(k:A ring) v m x y.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN m
        ==> ?n. ring_div k (ring_pow k y n) x IN v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN m ==> z IN v` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN v ==> z IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN v /\ y IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `y = ring_0(k:A ring)` THENL
   [EXISTS_TAC `1` THEN ASM_SIMP_TAC[RING_POW_1; ring_div; RING_MUL_LZERO;
                                      RING_INV];
    ALL_TAC] THEN
  ASM_CASES_TAC `(x:A) IN v` THENL
   [ALL_TAC;
    EXISTS_TAC `0` THEN
    ASM_SIMP_TAC[ring_pow; ring_div; RING_MUL_LID; RING_INV] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A` o last o CONJUNCTS) THEN
    ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
    ALGEBRAIC_VALUATION_SUBRING_DIVIDES_POW) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[ring_divides; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] FIELD_MUL_LINV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `w:A`; `ring_inv k (x:A)`]
   (RING_RULE `!r a b c:A. ring_mul r c a = ring_1 r
                           ==> ring_mul r (ring_mul r a b) c = b`)) THEN
  ASM_SIMP_TAC[RING_INV]);;

let ALGEBRAIC_VALUATION_SUBRING_PRIME_IDEAL = prove
 (`!(k:A ring) v m q.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime_ideal (subring_generated k v) q /\ ~(q = m)
        ==> q = {ring_0 k}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
  ASM_SIMP_TAC[PROPER_IDEAL; SUBRING_GENERATED] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:A->bool) SUBSET v` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 k IN (q:A->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP IN_RING_IDEAL_0) THEN
    REWRITE_TAC[SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `(q:A->bool) SUBSET m` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(ring_1 k IN (q:A->bool))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_1 k = ring_mul k x (ring_inv k x):A` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[subring_of];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `q:A->bool`;
                   `x:A`; `ring_inv k x:A`] IN_RING_IDEAL_RMUL) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN EQ_TAC THENL
   [DISCH_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(q:A->bool = m)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  ASM_CASES_TAC `y:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
    ALGEBRAIC_VALUATION_SUBRING_DIVIDES_POW) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `q:A->bool`; `y:A`;
                 `n:num`] RING_POW_IN_PRIME_IDEAL) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               RING_POW_SUBRING_GENERATED] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `q:A->bool`;
                 `x:A`; `z:A`] IN_RING_IDEAL_RMUL) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SIMP_TAC[]);;

let ALGEBRAIC_VALUATION_SUBRING_HOMOMORPHISM_MAXIMAL = prove
 (`!(k:A ring) (l:B ring) v m f p x.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        field l /\ prime p /\ ring_char l = p /\
        ring_homomorphism(subring_generated k v,l) f /\ x IN m
        ==> f x = ring_0 l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `l:B ring`; `f:A->B`]
    PRIME_IDEAL_RING_KERNEL) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_TAC THEN
  ASM_CASES_TAC `ring_kernel(subring_generated k v,l) (f:A->B) = m` THENL
   [UNDISCH_TAC `(x:A) IN m` THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SIMP_TAC[ring_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_kernel(subring_generated k v,l) (f:A->B)`]
    ALGEBRAIC_VALUATION_SUBRING_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; ring_kernel; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_of_num k p:A`) THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `l:B ring`; `f:A->B`]
    RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL; DIVIDES_ZERO] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  MESON_TAC[RING_OF_NUM; RING_OF_NUM_SUBRING_GENERATED]);;


let ALGEBRAIC_VALUATION_SUBRING_HOMOMORPHISM_EQ_ZERO = prove
 (`!(k:A ring) (l:B ring) v m f p c.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        field l /\ prime p /\ ring_char l = p /\
        ring_homomorphism(subring_generated k v,l) f /\ c IN v
        ==> (f c = ring_0 l <=> c IN m)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    MATCH_MP_TAC ALGEBRAIC_VALUATION_SUBRING_HOMOMORPHISM_MAXIMAL THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`] THEN
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN ASM_CASES_TAC `(c:A) IN m` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN v ==> z IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c = ring_0(k:A ring)) /\ ring_inv k c IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->B)(ring_1 k) = ring_1 l /\
    (!a b. a IN v /\ b IN v ==> f(ring_mul k a b) = ring_mul l (f a) (f b)) /\
    (!a. a IN v ==> f a IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(subring_generated k v,l) (f:A->B)` THEN
    ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`] FIELD_MUL_RINV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(f:A->B)(ring_mul k c (ring_inv k c)) = ring_mul l (f c) (f(ring_inv k c))`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LZERO; FIELD_NONTRIVIAL]);;
