(* Pruned for this repository: 2 of the 23 theorems of this file are kept.   *)

needs "FLT/curverestrict.ml";;

(* ------------------------------------------------------------------------- *)
(* Layers mf(j x) of the compositum                                          *)
(* ------------------------------------------------------------------------- *)

(* A layer E = mf(j x), x IN ll algebraic over k1, of the compositum mf: a   *)
(* finite extension of mf whose degree is at most the degree d >= 1 of the   *)
(* minimal polynomial of x over k1.                                          *)
let ALGEBRAIC_COMPOSITUM_LAYER_DEGREE = prove
 (`!ll l (j:B->C) k1 f0 mf x.
        field_extension (ll,l) j /\ k1 subfield_of ll /\
        mf = subfield_generated l (IMAGE j k1 UNION f0) /\
        x IN ring_carrier ll /\
        algebraic_over (subring_generated ll k1,ll) I x
        ==> field mf /\
            field_extension (subring_generated ll k1,mf) j /\
            field_extension (mf,l) I /\
            ring_carrier mf SUBSET
            ring_carrier (subfield_generated l (j x INSERT ring_carrier mf)) /\
            j x IN
            ring_carrier (subfield_generated l (j x INSERT ring_carrier mf)) /\
            field_extension
             (mf,subfield_generated l (j x INSERT ring_carrier mf)) I /\
            finite_extension
             (mf,subfield_generated l (j x INSERT ring_carrier mf)) I /\
            extension_degree
             (mf,subfield_generated l (j x INSERT ring_carrier mf)) I <=
            poly_deg (subring_generated ll k1)
             (minimal_polynomial (subring_generated ll k1,ll) I x) /\
            1 <= poly_deg (subring_generated ll k1)
                  (minimal_polynomial (subring_generated ll k1,ll) I x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `mf:C ring`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subfield_of] o
    check (fun th -> concl th = `(k1:B->bool) subfield_of ll`)) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated ll k1) = (k1:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `field (mf:C ring)` ASSUME_TAC THENL
   [EXPAND_TAC "mf" THEN MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (subring_generated ll k1,l) (j:B->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_FROM_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (subring_generated ll k1,mf) (j:B->C)`
  ASSUME_TAC THENL
   [EXPAND_TAC "mf" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (mf,l) (I:C->C)` ASSUME_TAC THENL
   [EXPAND_TAC "mf" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier mf SUBSET ring_carrier (l:C ring)` ASSUME_TAC
  THENL
   [EXPAND_TAC "mf" THEN REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) x IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (subring_generated ll k1,l) (j:B->C) (j x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `j:B->C`; `subring_generated ll (k1:B->bool)`;
                   `ll:B ring`; `l:C ring`; `x:B`]
      ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[I_O_ID] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (mf,l) (I:C->C) (j(x:B))` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`j:B->C`; `I:C->C`;
      `subring_generated ll (k1:B->bool)`; `mf:C ring`; `l:C ring`;
      `(j:B->C) x`] ALGEBRAIC_OVER_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `mf:C ring`; `l:C ring`; `(j:B->C) x`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier mf SUBSET
    ring_carrier (subfield_generated l ((j:B->C) x INSERT ring_carrier mf))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`I:C->C`; `mf:C ring`;
      `subfield_generated l ((j:B->C) x INSERT ring_carrier mf)`;
      `l:C ring`] FIELD_EXTENSION_INTO_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC
   `p = minimal_polynomial (subring_generated ll k1,ll) (I:B->B) x` THEN
  SUBGOAL_THEN `field_extension (subring_generated ll k1,ll) (I:B->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[subfield_of; SUBRING_GENERATED_SUBSET_CARRIER] THEN
    ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBRING_GENERATED_SUBSET_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p IN ring_carrier(poly_ring (subring_generated ll k1) (:1)) /\
    ~(p = poly_0 (subring_generated ll (k1:B->bool)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IN_CARRIER; MINIMAL_POLYNOMIAL_NONZERO];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`I:B->B`; `subring_generated ll (k1:B->bool)`;
                   `ll:B ring`; `x:B`] EXTENSION_DEGREE_SIMPLE) THEN
    MP_TAC(ISPECL [`I:B->B`; `subring_generated ll (k1:B->bool)`;
                   `ll:B ring`; `x:B`] FINITE_SIMPLE_ALGEBRAIC_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~((n:num) = 0) ==> 1 <= n`) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `poly_deg (subring_generated ll k1)
                                            (p:(1->num)->B)`)) THEN
    ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0; FINITE_IMP_FIELD_EXTENSION]] THEN
  TRANS_TAC LE_TRANS `poly_deg mf ((j:B->C) o (p:(1->num)->B))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MINIMAL_POLYNOMIAL_DEG_LE THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_homomorphism (subring_generated ll k1,mf) (j:B->C) /\
      ring_monomorphism (subring_generated ll k1,mf) j`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated ll (k1:B->bool)`; `mf:C ring`;
                     `j:B->C`; `(:1)`] RING_HOMOMORPHISM_POLY_RINGS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
      DISCH_THEN(MP_TAC o SPEC `p:(1->num)->B`) THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated ll (k1:B->bool)`; `mf:C ring`;
                     `j:B->C`; `p:(1->num)->B`]
        POLY_EQ_0_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL];
      SUBGOAL_THEN `ring_homomorphism (mf,l) (I:C->C)` ASSUME_TAC THENL
       [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
      ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; I_O_ID] THEN
      MP_TAC(ISPECL [`I:B->B`; `j:B->C`; `subring_generated ll (k1:B->bool)`;
                     `ll:B ring`; `l:C ring`; `x:B`]
        MINIMAL_POLYNOMIAL_VANISHES_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[I_O_ID; poly_eval]];
    MATCH_MP_TAC POLY_DEG_HOMOMORPHIC_IMAGE THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
    ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

(* Inverses in a generated subfield of a field are those of the field.       *)
let RING_INV_SUBFIELD_GENERATED_FIELD = prove
 (`!(l:C ring) s z.
        field l /\ z IN ring_carrier (subfield_generated l s)
        ==> ring_inv l z IN ring_carrier (subfield_generated l s) /\
            ring_inv (subfield_generated l s) z = ring_inv l z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(subfield_generated l (s:C->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  ASM_CASES_TAC `z:C = ring_0 l` THENL
   [ASM_REWRITE_TAC[RING_INV_0] THEN
    MP_TAC(ISPEC `subfield_generated l (s:C->bool)` RING_INV_0) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPEC `subfield_generated l (s:C->bool)` RING_0) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_INV THEN
      ASM_REWRITE_TAC[SUBFIELD_SUBFIELD_GENERATED_EQ];
      MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[]]]);;
