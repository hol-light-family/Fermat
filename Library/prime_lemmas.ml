(* ========================================================================= *)
(* Lemmas on the prime factors of a number and on coprimality beside         *)
(* Library/prime.ml.                                                         *)
(* ========================================================================= *)

needs "Library/prime.ml";;

let COPRIME_DIV_NONZERO = prove
 (`!n q. coprime(q,n DIV q) ==> ~(q = 0)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `q = 0` THEN
  ASM_REWRITE_TAC[DIV_ZERO; COPRIME_0; ARITH_EQ]);;
