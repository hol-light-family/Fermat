(* Pruned for this repository: 3 of the 16 theorems of this file are kept.   *)

needs "FLT/curvetrace.ml";;
needs "Algebra/dvr.ml";;

(* ------------------------------------------------------------------------- *)
(* Ring maps on subrings                                                     *)
(* ------------------------------------------------------------------------- *)

(* a ring map on a subring, elementwise *)
let RING_HOMOMORPHISM_ON_SUBRING_CLAUSES = prove
 (`!(r:A ring) (r':B ring) s f.
        s subring_of r /\ ring_homomorphism (subring_generated r s,r') f
        ==> (!x. x IN s ==> f x IN ring_carrier r') /\
            f (ring_0 r) = ring_0 r' /\ f (ring_1 r) = ring_1 r' /\
            (!x. x IN s ==> f (ring_neg r x) = ring_neg r' (f x)) /\
            (!x y. x IN s /\ y IN s
                   ==> f (ring_add r x y) = ring_add r' (f x) (f y)) /\
            (!x y. x IN s /\ y IN s
                   ==> f (ring_sub r x y) = ring_sub r' (f x) (f y)) /\
            (!x y. x IN s /\ y IN s
                   ==> f (ring_mul r x y) = ring_mul r' (f x) (f y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
               RING_SUB_SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation at rational places                                             *)
(* ------------------------------------------------------------------------- *)

(* evaluation at a rational place, elementwise *)
let CURVE_RATIONAL_PLACE_EVAL_CLAUSES = prove
 (`!k l (h:A->B) w.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1
        ==> (!x. x IN w ==> curve_eval (k,l) h w x IN ring_carrier k) /\
            curve_eval (k,l) h w (ring_0 l) = ring_0 k /\
            curve_eval (k,l) h w (ring_1 l) = ring_1 k /\
            (!x. x IN w
                 ==> curve_eval (k,l) h w (ring_neg l x) =
                     ring_neg k (curve_eval (k,l) h w x)) /\
            (!x y. x IN w /\ y IN w
                   ==> curve_eval (k,l) h w (ring_add l x y) =
                       ring_add k (curve_eval (k,l) h w x)
                                  (curve_eval (k,l) h w y)) /\
            (!x y. x IN w /\ y IN w
                   ==> curve_eval (k,l) h w (ring_sub l x y) =
                       ring_sub k (curve_eval (k,l) h w x)
                                  (curve_eval (k,l) h w y)) /\
            (!x y. x IN w /\ y IN w
                   ==> curve_eval (k,l) h w (ring_mul l x y) =
                       ring_mul k (curve_eval (k,l) h w x)
                                  (curve_eval (k,l) h w y)) /\
            (!a. a IN ring_carrier k ==> curve_eval (k,l) h w (h a) = a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:A ring`; `w:B->bool`;
                 `curve_eval (k,l) (h:A->B) w`]
    RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
  ASM_SIMP_TAC[CURVE_EVAL_RING_HOMOMORPHISM; CURVE_EVAL_CONST]);;

(* at a rational place the elements of w with values in a subring av of      *)
(* k form a subring of l                                                     *)
let CURVE_EVAL_PREIMAGE_SUBRING = prove
 (`!k l (h:A->B) w av.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ av subring_of k
        ==> {y | y IN w /\ curve_eval (k,l) h w y IN av} subring_of l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_RATIONAL_PLACE_EVAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_NEG;
               IN_SUBRING_ADD; IN_SUBRING_MUL] THEN
  ASM_MESON_TAC[SUBSET]);;
