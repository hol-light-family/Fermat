(* Pruned for this repository: 3 of the 13 theorems of this file are kept.   *)

let ml_p_sqsub_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_point.ml";;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
type_invention_error := false;;
needs "FLT/ml_p_points.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/cohrungp.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/cohcornerrank.ml";;
type_invention_error := false;;
needs "FLT/cycloinertia.ml";;
type_invention_error := false;;
needs "FLT/galrepfrob.ml";;

type_invention_error := true;;

let ml_p_sqsub_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Three helpers for long goals: mlsq_has (a constant occurs in a term),     *)
(* mlsq_label (label the assumption picked by a test), mlsq_fv (the free     *)
(* variable of the goal with a given name).                                  *)
(* ------------------------------------------------------------------------- *)

let mlsq_has c tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = c)) tm;;

let mlsq_label s p =
  FIRST_X_ASSUM(LABEL_TAC s o check (fun th -> p (concl th)));;

let mlsq_fv ((asl,w):goal) s =
  find (fun x -> fst(dest_var x) = s)
       (frees w @ flat (map (fun (_,th) -> frees(concl th)) asl));;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Pure tensors of elements outside the carriers. free_module_basis r k i is *)
(* the zero function for i outside k, so module_tensor x y is the zero of    *)
(* the tensor product as soon as x or y is not in the carrier of its module; *)
(* hence tensor_ring_inl and tensor_ring_inr send an element outside the     *)
(* carrier to the zero of the tensor ring.                                   *)
(* ------------------------------------------------------------------------- *)

let MLSQ_MODULE_TENSOR_OUTSIDE = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (H:C group) (f:A->C->C) x y.
        ~(x IN group_carrier G /\ y IN group_carrier H)
        ==> module_tensor r ((G,e),(H,f)) x y =
            group_id(FST(tensor_module r ((G,e),(H,f))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~((x:B,y:C) IN group_carrier (G:B group) CROSS group_carrier (H:C group))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_CROSS]; ALL_TAC] THEN
  REWRITE_TAC[module_tensor; tensor_module] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                 `f:A->C->C`] SUBMODULE_TENSOR_RELATIONS) THEN
  ABBREV_TAC
   `nn = tensor_relations (r:A ring)
           ((G:B group,e:A->B->B),(H:C group,f:A->C->C))` THEN
  ABBREV_TAC
   `ix = group_carrier (G:B group) CROSS group_carrier (H:C group)` THEN
  REWRITE_TAC[FREE_MODULE; quotient_module; FST; submodule] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(nn:((B#C)->A)->bool) normal_subgroup_of
    sum_group ix (\i:B#C. ring_additive_group (r:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUM_GROUP;
                 ABELIAN_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
  SUBGOAL_THEN
   `free_module_basis (r:A ring) ix (x:B,y:C) =
    group_id(sum_group ix (\i:B#C. ring_additive_group r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[free_module_basis; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `j:B#C` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC RIGHT_COSET_ID THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]]);;

let MLSQ_TENSOR_RING_INR_OUTSIDE = prove
 (`!(r:A ring) (s:B ring) (t:C ring) (h:A->B) (k:A->C) y.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ~(y IN ring_carrier t)
        ==> tensor_ring_inr (r,s,t) (h,k) y =
            ring_0(tensor_ring (r,s,t) (h,k))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TENSOR_RING] THEN
  REWRITE_TAC[tensor_ring_inr; algebra_module] THEN
  MATCH_MP_TAC MLSQ_MODULE_TENSOR_OUTSIDE THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The projection HA -> T_m of the local Hecke algebra takes its values in   *)
(* the carrier of T_m at EVERY argument: at an element outside the carrier   *)
(* of HA its value is the zero of T_m.                                       *)
(* ------------------------------------------------------------------------- *)

let MLSQ_HECKE_LOCAL_PROJECTION_IN_CARRIER = prove
 (`!(O:B ring) (HA:A ring) (kf:K ring) (pl:B->K) (theta:A->K) a.
        residue_map (O,kf) pl /\ ring_homomorphism(HA,kf) theta
        ==> hecke_local_projection O HA kf pl theta a IN
            ring_carrier(hecke_local_algebra O HA kf pl theta)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_local_projection; hecke_local_algebra; o_THM] THEN
  MATCH_MP_TAC RING_FRACTIONATE_IN_CARRIER THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
                   `theta:A->K`] HECKE_CHAR_KERNEL_MAXIMAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[hecke_char_kernel] THEN
    MP_TAC(ISPECL
     [`hecke_base_algebra (O:B ring) (HA:A ring)`; `kf:K ring`;
      `hecke_residual_character (O:B ring) (HA:A ring) (kf:K ring) pl theta`]
     RING_LOCALIZATION_KERNEL_LIFT) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[RESIDUE_MAP_FIELD]; SIMP_TAC[]];
    REWRITE_TAC[hecke_base_algebra] THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier HA` THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `HA:A ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR;
                   RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
      ASM_SIMP_TAC[MLSQ_TENSOR_RING_INR_OUTSIDE;
                   RING_HOMOMORPHISM_INTEGER_RING_OF_INT; RING_0]]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag for invented type variables are restored.      *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_p_sqsub_saved_interface;;
type_invention_error := ml_p_sqsub_saved_tie;;
