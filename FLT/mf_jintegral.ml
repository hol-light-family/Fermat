(* ========================================================================= *)
(* Level N modular functions are integral and algebraic over C(j): if        *)
(* N <> 0, G is holomorphic on the upper half plane and invariant under      *)
(* Gamma(N), and G(B z) * Delta^m is bounded at infinity for every           *)
(* B in SL2(Z), then G is a root of a monic polynomial of degree d whose     *)
(* coefficients are polynomials in j, with 1 <= d.                           *)
(*                                                                           *)
(* Theorem:                                                                  *)
(*   GAMMAN_MODFUN_INTEGRAL_J                                                *)
(*     (G stands for g / Delta^m, as a function on the upper half plane,     *)
(*     with Delta = modular_discriminant, j = klein_j and Gamma(N) =         *)
(*     principal_congruence_subgroup N; the q-expansion is injective, so     *)
(*     the monic relation is an identity on the upper half plane)            *)
(*                                                                           *)
(* Route: LEVEL_FRACTION_OF_STABLE_FAMILY writes G as a quotient a / b of    *)
(* functions in every class holding the constants, j and the level N Fricke  *)
(* functions, and LEVEL_FRACTION_MONIC_J gives the monic relation            *)
(* (GAMMAN_MODFUN_INTEGRAL_J).                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/modcurve_levelfraction.ml";;
needs "FLT/mf_frickeorbit.ml";;
needs "FLT/mf_qcoeffwidth.ml";;
needs "FLT/uhp_monicrel.ml";;
needs "FLT/mf_levelfracstable.ml";;
needs "FLT/mf_cyclorational.ml";;
needs "FLT/mf_parhoms.ml";;

let GAMMAN_MODFUN_INTEGRAL_J = prove
 (`!N m (G:complex->complex).
     ~(N = 0) /\ G holomorphic_on upper_halfplane /\
     (!C z. C IN principal_congruence_subgroup N /\ z IN upper_halfplane
      ==> G(fractional_linear C z) = G z) /\
     (!B. B IN group_carrier modular_group
      ==> bounded_at_infinity (\z. G(fractional_linear B z) *
       modular_discriminant z pow m))
     ==> ?d n (c:num->num->complex).
           1 <= d /\
           !z. z IN upper_halfplane
               ==> G z pow d +
                   vsum (0..d - 1)
                        (\i. vsum (0..n) (\k. c i k * klein_j z pow k) *
                          G z pow i) =
                   Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `G:complex->complex`]
    LEVEL_FRACTION_OF_STABLE_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `m:num` THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:complex->complex`
     (X_CHOOSE_THEN `b:complex->complex` ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`N:num`; `a:complex->complex`; `b:complex->complex`;
    `G:complex->complex`]
                LEVEL_FRACTION_MONIC_J) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `m:num` THEN
    ASM_SIMP_TAC[];
    DISCH_THEN ACCEPT_TAC]);;
