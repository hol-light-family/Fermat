(* ========================================================================= *)
(* The Eisenstein series E1(chi_-3).                                         *)
(*                                                                           *)
(*   sigma_chi3, e1_chi3 (1 + 6 sum sigma q^n)                               *)
(*   E1_CHI3_0, E1_CHI3_1                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/ringtheory.ml";;
needs "Library/modules.ml";;
needs "FLT/ltgalois.ml";;
needs "FLT/mf_heckealgebra.ml";;

let sigma_chi3 = new_definition
 `sigma_chi3 n =
        if n = 0 then (&0:int) else isum {d | d divides n} chi_neg_three`;;

let e1_chi3 = new_definition
 `e1_chi3 n = if n = 0 then (&1:int) else &6 * sigma_chi3 n`;;

let E1_CHI3_0 = prove
 (`e1_chi3 0 = &1`,
  REWRITE_TAC[e1_chi3]);;

let E1_CHI3_1 = prove
 (`e1_chi3 1 = &6`,
  REWRITE_TAC[e1_chi3; sigma_chi3; ARITH_EQ; DIVIDES_ONE; SING_GSPEC;
              ISUM_SING; CHI_NEG_THREE_VALUES] THEN
  CONV_TAC INT_REDUCE_CONV);;
