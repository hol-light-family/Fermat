(* Pruned for this repository: 2 of the 12 theorems of this file are kept.   *)

needs "Elliptic/ectors.ml";;

let EC_FULL_TORSION_STRUCTURE = prove
 (`!f a1 a2 a3 a4 a6:A n:num.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        CARD {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                  group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE} =
        n EXP 2
        ==> subgroup_generated (ec_group(f,a1,a2,a3,a4,a6))
              {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                   group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE}
            isomorphic_group
            prod_group (integer_mod_group n) (integer_mod_group n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORSION_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
         group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE}
    subgroup_of ec_group(f,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
           group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE} =
      group_kernel (ec_group(f,a1,a2,a3,a4,a6),ec_group(f,a1,a2,a3,a4,a6))
                   (\x. group_pow (ec_group(f,a1,a2,a3,a4,a6)) x n)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_kernel; EC_GROUP; EC_GROUP_NONSINGULAR;
                   ec_nonsingular] THEN
      REWRITE_TAC[IN];
      MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_EC_GROUP]];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_ABELIAN_GROUP_TWO_CYCLIC_EQ THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
               ABELIAN_EC_GROUP; GROUP_POW_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `l:num`]
    EC_TORSION_CARD_LE) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN STRIP_TAC THEN
  TRANS_TAC LE_TRANS
   `CARD {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
              group_pow (ec_group(f,a1,a2,a3,a4,a6)) p l = NONE}` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[EC_GROUP] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Galois action on torsion points.                                          *)
(* ------------------------------------------------------------------------- *)

(* For a ring monomorphism h between algebraically closed fields k and l, a  *)
(* curve over k with nonzero discriminant and ~(ring_char k divides n),      *)
(* ec_map h is a bijection from the n-torsion over k onto that of the curve  *)
(* with coefficients h a1, ..., h a6 over l.                                 *)
let EC_TORSION_MAP_BIJ = prove
 (`!k l (h:A->B) a1 a2 a3 a4 a6 n.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        ring_monomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(ring_char k divides n)
        ==> BIJ (ec_map h)
                {p | ec_curve(k,a1,a2,a3,a4,a6) p /\
                     group_pow (ec_group(k,a1,a2,a3,a4,a6)) p n = NONE}
                {p | ec_curve(l,h a1,h a2,h a3,h a4,h a6) p /\
                     group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) p n =
                     NONE}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_DISC_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORSION_MAP) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                `(h:A->B) a4`; `(h:A->B) a6`; `n:num`]
    EC_TORSION_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    STRIP_TAC] THEN
  ABBREV_TAC
   `s = {p | ec_curve(k:A ring,a1,a2,a3,a4,a6) p /\
             group_pow (ec_group(k,a1,a2,a3,a4,a6)) p n = NONE}` THEN
  ABBREV_TAC
   `t = {p | ec_curve(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) p /\
             group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) p n = NONE}` THEN
  SUBGOAL_THEN
   `!x y. x IN s /\ y IN s /\ ec_map (h:A->B) x = ec_map h y ==> x = y`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A#A)option->bool`; `t:(B#B)option->bool`;
                 `ec_map(h:A->B)`] SURJECTIVE_IFF_INJECTIVE_GEN) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[BIJ; INJ; SURJ]);;
