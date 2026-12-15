(* Pruned for this repository: 4 of the 27 theorems of this file are kept.   *)

let mg_rb_frobenius_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ecnotions.ml";;
type_invention_error := mg_rb_frobenius_saved_tie;;

let mg_rb_frobenius_saved_interface = !the_interface;;
prioritize_complex();;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* An endomorphism of an abelian group on a plane of p-torsion, in integer   *)
(* coordinates. G is an abelian group, x and y are independent modulo p      *)
(* (the combinations x^i y^j, written with group_zpow, are equal exactly     *)
(* when the exponents are congruent modulo p), and psi is an endomorphism    *)
(* with psi x = x^a y^c and psi y = x^b y^d: the matrix of psi is (a b; c    *)
(* d).                                                                       *)
(* ========================================================================= *)

let TORSION_PLANE_HOM = prove
 (`!G (x:A) y (psi:A->A) a b c d.
        abelian_group G /\ group_homomorphism(G,G) psi /\
        x IN group_carrier G /\ y IN group_carrier G /\
        psi x = group_mul G (group_zpow G x a) (group_zpow G y c) /\
        psi y = group_mul G (group_zpow G x b) (group_zpow G y d)
        ==> !i j. psi(group_mul G (group_zpow G x i) (group_zpow G y j)) =
                  group_mul G (group_zpow G x (a * i + b * j))
                              (group_zpow G y (c * i + d * j))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
  ASM_SIMP_TAC[GROUP_ZPOW; FRC_LIN_ZPOW; FRC_LIN_MUL]);;

(* The inverse of a combination, and the unit as a combination.              *)

let TORSION_PLANE_INV = prove
 (`!G (x:A) y i j.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_inv G (group_mul G (group_zpow G x i) (group_zpow G y j)) =
            group_mul G (group_zpow G x (--i)) (group_zpow G y (--j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`; `i:int`; `j:int`; `-- &1:int`]
    FRC_LIN_ZPOW) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MINUS1; GROUP_MUL; GROUP_ZPOW] THEN
  REWRITE_TAC[INT_ARITH `i * -- &1:int = --i`]);;

let TORSION_PLANE_ID = prove
 (`!G (x:A) y.
        group_id G =
        group_mul G (group_zpow G x (&0)) (group_zpow G y (&0))`,
  SIMP_TAC[GROUP_ZPOW_0; GROUP_MUL_LID; GROUP_ID]);;

(* ========================================================================= *)
(* A basis of the n-torsion of an elliptic curve as a plane with integer     *)
(* coordinates.                                                              *)
(* ========================================================================= *)

let EC_TORSION_BASIS_PLANE = prove
 (`!f a1 a2 a3 a4 a6 n P Q:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q)
        ==> abelian_group(ec_group(f,a1,a2,a3,a4,a6)) /\
            P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
            Q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
            (!i j i' j'.
               group_mul (ec_group(f,a1,a2,a3,a4,a6))
                 (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) P i)
                 (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) Q j) =
               group_mul (ec_group(f,a1,a2,a3,a4,a6))
                 (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) P i')
                 (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) Q j') <=>
               (i == i') (mod &n) /\ (j == j') (mod &n)) /\
            (!z. z IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
                 group_pow (ec_group(f,a1,a2,a3,a4,a6)) z n =
                 group_id(ec_group(f,a1,a2,a3,a4,a6))
                 ==> ?i j. z = group_mul (ec_group(f,a1,a2,a3,a4,a6))
                          (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) P i)
                          (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) Q j))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GRA_EC_SETTING) THEN
  ABBREV_TAC `G = ec_group(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `cd = ec_torsion_coords (f:A ring,a1,a2,a3,a4,a6) n (P,Q)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FRC_INDEP THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`i:num`; `j:num`] th) THEN
      MP_TAC(SPECL [`i':num`; `j':num`] th)) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[PAIR_EQ];
    X_GEN_TAC `z:(A#A)option` THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`&(FST((cd:(A#A)option->num#num) z)):int`;
      `&(SND((cd:(A#A)option->num#num) z)):int`] THEN
    REWRITE_TAC[GROUP_NPOW] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag are restored.                                  *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_rb_frobenius_saved_interface;;
type_invention_error := mg_rb_frobenius_saved_tie;;
