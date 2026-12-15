(* Pruned for this repository: 3 of the 16 theorems of this file are kept.   *)

let mg_x0model_dictbase_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_kronecker.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_ffk_finrank.ml";;
type_invention_error := false;;
needs "FLT/modcurve_extscalarsfull.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfull.ml";;
type_invention_error := false;;
needs "FLT/mg_ffk_x0full.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "Elliptic/ecgalq.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eqfull.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/modffbarc.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

let mg_x0model_dictbase_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* j(q^N) is not 0.                                                          *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QEXPAND_MODULAR_JQ_NONZERO = prove
 (`!(k:A ring) N.
        field k /\ ~(N = 0)
        ==> ~(laurent_qexpand k N (modular_jq k) = ring_0 (laurent_field k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `modular_jq (k:A ring)`;
    `ring_0 (laurent_field (k:A ring))`] LAURENT_QEXPAND_INJECTIVE) THEN
  ASM_SIMP_TAC[MODULAR_JQ; RING_0; LAURENT_ORD_MODULAR_JQ]);;

(* ------------------------------------------------------------------------- *)
(* The residues prime to N are a subgroup of the units modulo N, and its     *)
(* group Gamma_H(N) is Gamma_0(N).                                           *)
(* ------------------------------------------------------------------------- *)

let ZMOD_UNIT_SUBGROUP_ALL_COPRIME = prove
 (`!N. zmod_unit_subgroup N {h | coprime(h,N)}`,
  GEN_TAC THEN REWRITE_TAC[zmod_unit_subgroup; IN_ELIM_THM; COPRIME_1] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    EXISTS_TAC `a * b:num` THEN
    ASM_REWRITE_TAC[COPRIME_LMUL; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INTEGER_RULE;
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:num`; `1`; `N:num`] CONG_SOLVE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `b:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(a * b == 1) (mod N)` THEN CONV_TAC NUMBER_RULE;
      UNDISCH_TAC `(a * b == 1) (mod N)` THEN
      REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL]]]);;

let GAMMAH_ALL_COPRIME = prove
 (`!N. ~(N = 0) ==> gammaH N {h | coprime(h,N)} = congruence_subgroup_0 N`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_MAT2; IN_GAMMAH; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  EQ_TAC THENL [SIMP_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`N:num`; `d:int`] INT_CONG_RNUM_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `h:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[num_coprime] THEN
  UNDISCH_TAC `(d:int == &h) (mod &N)` THEN
  UNDISCH_TAC `(&N:int) divides c` THEN
  UNDISCH_TAC `a * d - b * c:int = &1` THEN
  SPEC_TAC(`&h:int`,`e:int`) THEN SPEC_TAC(`&N:int`,`n:int`) THEN
  REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE);;

the_interface := mg_x0model_dictbase_saved_interface;;
type_invention_error := mg_x0model_dictbase_saved_tie;;
