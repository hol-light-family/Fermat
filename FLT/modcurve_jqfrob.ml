(* ========================================================================= *)
(* Frobenius identities for j(q^n) in characteristic p. For a field k of     *)
(* prime characteristic p, j = modular_jq k and j(q^n) = laurent_qexpand k n *)
(* (modular_jq k). Statements: j(q^n)^p = j(q^(p n)) (MODULAR_JQN_POW_CHAR); *)
(* j(q^(n p)) = j(q^n)^p (MODULAR_JQN_MUL_CHAR). The file needs              *)
(* FLT/modcurve_phi.ml (LAURENT_QEXPAND_QEXPAND).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 5 theorems of this file are kept.    *)

needs "FLT/modcurve_phi.ml";;

(* ------------------------------------------------------------------------- *)
(* Frobenius identities for j(q^n) in characteristic p.                      *)
(* ------------------------------------------------------------------------- *)

(* j(q^n)^p = j(q^(p n)) (MODULAR_JQN_POW_CHAR).                             *)

let MODULAR_JQN_POW_CHAR = prove
 (`!(k:A ring) p n.
        field k /\ prime p /\ ring_char k = p /\ ~(n = 0)
        ==> ring_pow (laurent_field k) (laurent_qexpand k n (modular_jq k)) p =
            laurent_qexpand k (p * n) (modular_jq k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM MODULAR_JQN_QEXPAND_CHAR; LAURENT_QEXPAND_QEXPAND;
               MODULAR_JQ]);;

(* j(q^(n p)) = j(q^n)^p (MODULAR_JQN_MUL_CHAR).                             *)

let MODULAR_JQN_MUL_CHAR = prove
 (`!(k:A ring) n p.
        field k /\ prime p /\ ring_char k = p /\ ~(n = 0)
        ==> laurent_qexpand k (n * p) (modular_jq k) =
            ring_pow (laurent_field k) (laurent_qexpand k n (modular_jq k)) p`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULAR_JQN_POW_CHAR THEN
  ASM_REWRITE_TAC[]);;
