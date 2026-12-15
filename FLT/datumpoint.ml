(* ========================================================================= *)
(* The file needs FLT/datumord.ml and FLT/tamecharacter.ml.                  *)
(*                                                                           *)
(* RING_VECTOR_LINE_COLUMN_2_INJECTIVE: a line stable under Ds, with Is      *)
(* acting trivially and Fs by scalars on the quotient, descends along an     *)
(* injective ring map (RING_VECTOR_LINE_COLUMN_2_POINTS at n = 1 of          *)
(* FLT/ordinarypoints.ml).                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

needs "FLT/datumord.ml";;
needs "FLT/tamecharacter.ml";;

(* ------------------------------------------------------------------------- *)
(* Descent of a stable line along an injective ring map.                     *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_LINE_COLUMN_2_INJECTIVE = prove
 (`!(Tr:E ring) (R:X ring) (chi:E->X) (P:E^2^2) (m:E^2^2) z.
        ring_homomorphism(Tr,R) chi /\
        (!x. x IN ring_carrier Tr /\ chi x = ring_0 R ==> x = ring_0 Tr) /\
        ring_matrix Tr P /\ ring_unit Tr (ring_matrix_det Tr P) /\
        ring_matrix Tr m /\ z IN ring_carrier Tr
        ==> (ring_matrix_vector_mul R (ring_matrix_map chi m)
               (lambda k. ring_matrix_map chi P$k$1) IN
             ring_vector_line R (lambda k. ring_matrix_map chi P$k$1)
             ==> ring_matrix_vector_mul Tr m (lambda k. P$k$1) IN
                 ring_vector_line Tr (lambda k. P$k$1)) /\
            ((!y:X^2. ring_vector R y
                      ==> ((lambda k. ring_sub R
                             (ring_matrix_vector_mul R
                               (ring_matrix_map chi m) y$k)
                             (ring_mul R (chi z) (y$k))):X^2) IN
                          ring_vector_line R
                            (lambda k. ring_matrix_map chi P$k$1))
             ==> !x:E^2. ring_vector Tr x
                         ==> ((lambda k. ring_sub Tr
                                (ring_matrix_vector_mul Tr m x$k)
                                (ring_mul Tr z (x$k))):E^2) IN
                             ring_vector_line Tr (lambda k. P$k$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`Tr:E ring`; `(\i:num. (R:X ring))`; `(\i:num. (chi:E->X))`; `1`;
    `P:E^2^2`; `m:E^2^2`; `z:E`] RING_VECTOR_LINE_COLUMN_2_POINTS)) THEN
  REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`; FORALL_UNWIND_THM2] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;
