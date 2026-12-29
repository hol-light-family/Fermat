(* Pruned for this repository: 2 of the 14 theorems of this file are kept.   *)

needs "ANT/ideal_norm.ml";;
needs "Library/matrix_groups.ml";;
needs "Algebra/completion.ml";;
needs "FLT/profinite.ml";;

(* ------------------------------------------------------------------------- *)
(* Reduction mod j^n. Two matrices over a have the same reduction mod j iff  *)
(* their entries are congruent mod j (RING_MATRIX_MAP_RING_COSET_EQ).        *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MAP_RING_COSET_EQ = prove
 (`!(a:A ring) j (x:A^N^M) y.
        ring_ideal a j /\ ring_matrix a x /\ ring_matrix a y
        ==> (ring_matrix_map (ring_coset a j) x =
             ring_matrix_map (ring_coset a j) y <=>
             !i k. 1 <= i /\ i <= dimindex(:M) /\ 1 <= k /\ k <= dimindex(:N)
                   ==> ring_sub a (x$i$k) (y$i$k) IN j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN STRIP_TAC THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
  ASM_SMT_TAC[RING_COSET_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The transition maps are the ring homomorphisms a/j^n -> a/j^m sending     *)
(* cosets to cosets (RING_QUOTIENT_LIFT_IDEAL_POW).                          *)
(* ------------------------------------------------------------------------- *)

let RING_QUOTIENT_LIFT_IDEAL_POW = prove
 (`!(a:A ring) j m n.
        ring_ideal a j /\ m <= n
        ==> ring_homomorphism
             (quotient_ring a (ideal_pow a j n),
              quotient_ring a (ideal_pow a j m))
             (ring_quotient_lift a (ideal_pow a j n)
               (ring_coset a (ideal_pow a j m))) /\
            !x. x IN ring_carrier a
                ==> ring_quotient_lift a (ideal_pow a j n)
                      (ring_coset a (ideal_pow a j m))
                      (ring_coset a (ideal_pow a j n) x) =
                    ring_coset a (ideal_pow a j m) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC RING_QUOTIENT_LIFT_VANISHING THEN
  SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW;
           QUOTIENT_RING_0] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ideal_pow a j m /\ x IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ideal_pow a j n SUBSET ideal_pow a j m /\
      ideal_pow a j n SUBSET ring_carrier (a:A ring)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
        ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
        SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW]];
      UNDISCH_TAC `(x:A) IN ideal_pow a j n` THEN SET_TAC[]];
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_POW]]);;
