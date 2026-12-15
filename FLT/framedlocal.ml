(* Pruned for this repository: 5 of the 45 theorems of this file are kept.   *)

needs "FLT/schlessinger.ml";;
needs "FLT/defcondition.ml";;

let RESIDUE_VECTOR_SURJECTIVE = prove
 (`!n (b:B ring) (a:A ring) f y.
        ring_epimorphism(b,a) f /\
        y IN group_carrier(FST(free_module a {i:num | i < n}))
        ==> ?x. x IN group_carrier(FST(free_module b {i | i < n})) /\
                residue_vector n f x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i:num. ?z. i < n ==> z IN ring_carrier b /\ (f:B->A) z = y i`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i:num < n` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y:num->A) i IN IMAGE (f:B->A) (ring_carrier b)` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(y:num->A) IN group_carrier(FST(free_module a {i:num | i < n}))` THEN
      REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `z:num->B`)] THEN
  EXISTS_TAC `RESTRICTION {i:num | i < n} (z:num->B)` THEN CONJ_TAC THENL
   [REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    UNDISCH_TAC
     `(y:num->A) IN group_carrier(FST(free_module a {i:num | i < n}))` THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; EXTENSIONAL] THEN
    STRIP_TAC THEN REWRITE_TAC[residue_vector; FUN_EQ_THM; RESTRICTION; o_THM;
                               IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i:num < n` THEN ASM_SIMP_TAC[] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Global conditions from local ones. restriction_condition i Q is the       *)
(* condition Q on rho o i; along a group homomorphism i the axiom            *)
(* lift_condition_strict passes from Q to it (RESTRICTION_CONDITION_STRICT), *)
(* since lifts and strict equivalence restrict (DEFORMATION_LIFT_RESTRICT,   *)
(* STRICTLY_EQUIVALENT_LIFTS_RESTRICT). family_condition S Q is the          *)
(* conjunction of the conditions Q v for v in S, with that axiom pointwise.  *)
(* Together these give that axiom for the global condition attached to local *)
(* ideal conditions at the places in S.                                      *)
(* ------------------------------------------------------------------------- *)

let DEFORMATION_LIFT_RESTRICT = prove
 (`!G (Gv:E group) n (k:K ring) rb (a:A ring) p (rho:H->(num->A)->num->A)
    (i:E->H).
        group_homomorphism(Gv,G) i /\ deformation_lift G n k rb a p rho
        ==> deformation_lift Gv n k (\g. rb (i g)) a p (\g. rho (i g))`,
  REWRITE_TAC[deformation_lift] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_PULLBACK THEN EXISTS_TAC `G:H group` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]]);;

let STRICTLY_EQUIVALENT_LIFTS_RESTRICT = prove
 (`!G (Gv:E group) n (a:A ring) (p:A->K) (rho:H->(num->A)->num->A) rho'
    (i:E->H).
        group_homomorphism(Gv,G) i /\ strictly_equivalent_lifts G n a p rho rho'
        ==> strictly_equivalent_lifts Gv n a p (\g. rho (i g))
                                      (\g. rho' (i g))`,
  REWRITE_TAC[strictly_equivalent_lifts] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `f:(num->A)->num->A` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]);;

let restriction_condition = new_definition
 `restriction_condition (i:E->H)
    (Q:A ring#(L->A)#(A->K)->(E->(num->A)->num->A)->bool)
    (x:A ring#(L->A)#(A->K)) (rho:H->(num->A)->num->A) <=>
        Q x (\g. rho (i g))`;;

let RESTRICTION_CONDITION_STRICT = prove
 (`!G (Gv:E group) n (k:K ring) rb l (pl:L->K) (i:E->H)
    (Q:A ring#(L->A)#(A->K)->(E->(num->A)->num->A)->bool).
        group_homomorphism(Gv,G) i /\
        lift_condition_strict Gv n k (\g. rb (i g)) (l,pl) Q
        ==> lift_condition_strict G n k rb (l,pl) (restriction_condition i Q)`,
  REWRITE_TAC[lift_condition_strict; restriction_condition] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `\g. (rho:H->(num->A)->num->A) ((i:E->H) g)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[DEFORMATION_LIFT_RESTRICT;
    STRICTLY_EQUIVALENT_LIFTS_RESTRICT]);;

let family_condition = new_definition
 `family_condition (S:W->bool)
    (Q:W->A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool)
    (x:A ring#(L->A)#(A->K)) (rho:H->(num->A)->num->A) <=>
        !v. v IN S ==> Q v x rho`;;

let FAMILY_CONDITION_STRICT = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) (S:W->bool)
    (Q:W->A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool).
        (!v. v IN S ==> lift_condition_strict G n k rb (l,pl) (Q v))
        ==> lift_condition_strict G n k rb (l,pl) (family_condition S Q)`,
  REWRITE_TAC[lift_condition_strict; family_condition] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:W` o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "artinian_local_algebra")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `rho:H->(num->A)->num->A` THEN ASM_SIMP_TAC[]);;
