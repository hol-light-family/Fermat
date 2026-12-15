(* ========================================================================= *)
(* The residue field for T = T_m. The file needs FLT/heckelocal.ml.          *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_FINITE_RESIDUE_FIELD: the residue field.            *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/heckelocal.ml";;

(* ------------------------------------------------------------------------- *)
(* The residue field, for T = T_m. T_m is local with a residue map onto k    *)
(* (HECKE_LOCAL_ALGEBRA_STRUCTURE), so its residue field T_m/m is isomorphic *)
(* to k (FIRST_RING_EPIMORPHISM_THEOREM) and finite when k is                *)
(* (HECKE_LOCAL_ALGEBRA_FINITE_RESIDUE_FIELD).                               *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_ALGEBRA_FINITE_RESIDUE_FIELD = prove
 (`!(O:B ring) (HA:A ring) (k:K ring) (pl:B->K) (theta:A->K) m.
        residue_map (O,k) pl /\ noetherian_ring O /\
        adically_complete O (ring_kernel (O,k) pl) /\
        ring_homomorphism(HA,k) theta /\
        (?b. FINITE b /\
             module_basis integer_ring
               (algebra_module (integer_ring,HA) (ring_of_int HA)) b) /\
        FINITE(ring_carrier k) /\
        maximal_ideal (hecke_local_algebra O HA k pl theta) m
        ==> FINITE(ring_carrier
                    (quotient_ring (hecke_local_algebra O HA k pl theta) m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `k:K ring`; `pl:B->K`;
                 `theta:A->K`] HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`hecke_local_algebra (O:B ring) (HA:A ring)
    (k:K ring) pl theta`;
                 `k:K ring`;
                 `hecke_local_residue (O:B ring) (HA:A ring)
                   (k:K ring) pl theta`]
    RESIDUE_MAP_IMP_LOCAL_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `maximal_ideal (hecke_local_algebra (O:B ring) (HA:A ring)
     (k:K ring) pl theta)
                  m` THEN
  ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC
   `residue_map (hecke_local_algebra (O:B ring) (HA:A ring)
     (k:K ring) pl theta,k)
                (hecke_local_residue O HA k pl theta)` THEN
  REWRITE_TAC[residue_map] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP FIRST_RING_EPIMORPHISM_THEOREM) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_RING_FINITENESS th]) THEN
  ASM_REWRITE_TAC[]);;
