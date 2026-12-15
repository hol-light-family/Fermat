(* Pruned for this repository: 6 of the 25 theorems of this file are kept.   *)

let ml_inputs_transport_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
type_invention_error := false;;
needs "ANT/local_fields.ml";;
type_invention_error := ml_inputs_transport_saved_tie;;

let ml_inputs_transport_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The quotient by the image of an ideal under a ring isomorphism is finite  *)
(* iff the quotient by the ideal is.                                         *)
(* ------------------------------------------------------------------------- *)

let MLTT_FINITE_QUOTIENT_ISOMORPHIC_IMAGE = prove
 (`!(r:A ring) (r':B ring) (f:A->B) j.
        ring_isomorphism(r,r') f /\ ring_ideal r j
        ==> (FINITE(ring_carrier(quotient_ring r' (IMAGE f j))) <=>
             FINITE(ring_carrier(quotient_ring r j)))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ISOMORPHIC_RING_FINITENESS THEN
  REWRITE_TAC[isomorphic_ring] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`; `j:A->bool`]
    RING_ISOMORPHISM_QUOTIENT_RING_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Galois representations. The image of an adic representation under a ring  *)
(* isomorphism is adic for the image of the ideal (a case of                 *)
(* GALOIS_REP_ADIC_BASE_CHANGE). Inertia groups, decomposition groups and    *)
(* Frobenius elements lie in the Galois group, so a representation has       *)
(* matrices with entries in the ring there.                                  *)
(* ------------------------------------------------------------------------- *)

let MLTT_GALOIS_SUBSETS = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        (!c m s. s IN group_carrier(inertia_group(k,l) h c m)
                 ==> s IN group_carrier(galois_group(k,l) h)) /\
        (!m s. s IN group_carrier(decomposition_group(k,l) h m)
               ==> s IN group_carrier(galois_group(k,l) h)) /\
        (!v m q s. is_frobenius_at (k,l) h (v,m) q s
                   ==> s IN group_carrier(galois_group(k,l) h))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_frobenius_at; inertia_group; DECOMPOSITION_GROUP;
              IN_ELIM_THM] THEN
  SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let MLTT_INERTIA_RING_MATRIX = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^N^N) c m s.
        galois_rep_adic (k,l) h a j r /\
        s IN group_carrier(inertia_group(k,l) h c m)
        ==> ring_matrix a (r s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_adic] THEN STRIP_TAC THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
  EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[MLTT_GALOIS_SUBSETS]);;

let MLTT_FROBENIUS_RING_MATRIX = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^N^N) v m q s.
        galois_rep_adic (k,l) h a j r /\
        is_frobenius_at (k,l) h (v,m) q s
        ==> ring_matrix a (r s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_adic] THEN STRIP_TAC THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
  EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[MLTT_GALOIS_SUBSETS]);;

(* ========================================================================= *)
(* The clauses of the existence texts under a ring isomorphism.              *)
(*                                                                           *)
(* In the lemmas of this section a is the ring of a text, f maps it to a     *)
(* ring b, u is the structure map from the coefficient ring o1 to a, j the   *)
(* maximal ideal of a and r a representation of the Galois group of l over   *)
(* k over a. Each lemma has a clause of a text at a (with what it needs      *)
(* beside it) as its last hypothesis and the same clause at b, f o u,        *)
(* IMAGE f j and \s. ring_matrix_map f (r s) as its conclusion, in the       *)
(* letters and the order of the texts, so that MATCH_MP applies it to the    *)
(* clause.                                                                   *)
(* ========================================================================= *)

let MLTT_ISOMORPHISM_COMPOSE_UNIT = prove
 (`!(o1:T ring) (a:R ring) (b:S ring) (u:T->R) (f:R->S).
        ring_homomorphism(o1,a) u /\ ring_isomorphism(a,b) f /\
        (!x. x IN ring_carrier o1 /\ ring_unit a (u x) ==> ring_unit o1 x)
        ==> (!x. x IN ring_carrier o1 /\ ring_unit b ((f o u) x)
                 ==> ring_unit o1 x)`,
  REWRITE_TAC[o_THM] THEN
  SMT_TAC[RING_UNIT_ISOMORPHIC_IMAGE_EQ; RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The trace and the determinant at a Frobenius element.                     *)
(* ------------------------------------------------------------------------- *)

let MLTT_FROBENIUS_TRACE_DET_MAP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (b:S ring) (f:R->S)
    (r:(B->B)->R^N^N) v m p s (u:T->R) t.
        ring_homomorphism(a,b) f /\ galois_rep_adic (k,l) h a j r /\
        is_frobenius_at (k,l) h (v,m) p s /\
        ring_matrix_trace a (r s) = u t /\
        ring_matrix_det a (r s) = ring_of_num a p
        ==> ring_matrix_trace b (ring_matrix_map f (r s)) = (f o u) t /\
            ring_matrix_det b (ring_matrix_map f (r s)) = ring_of_num b p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `ring_matrix (a:R ring) ((r:(B->B)->R^N^N) s)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC MLTT_FROBENIUS_RING_MATRIX THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `j:R->bool`; `v:B->bool`;
      `m:B->bool`; `p:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `b:S ring`; `f:R->S`; `(r:(B->B)->R^N^N) s`]
    RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`a:R ring`; `b:S ring`; `f:R->S`; `(r:(B->B)->R^N^N) s`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]));;

(* ========================================================================= *)
(* The existence text on the points of a Hecke algebra.                      *)
(*                                                                           *)
(* mltt_es0_tm is the text at one level N and one set sp: for every point    *)
(* chi of gamma0_hecke_algebra N sp in a complete discrete valuation ring a  *)
(* with finite residue field of characteristic p, a finite extension b of a  *)
(* and an adic representation rb over b with the traces hh(chi(T_l)) at the  *)
(* primes l outside sp that do not divide N, unramified at the primes other  *)
(* than p that do not divide N. It is the antecedent on the points of        *)
(* HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM (FLT/pointdatum.ml) at HA =          *)
(* gamma0_hecke_algebra N sp, Ttl l = heckerest N (hecke l 2), S = sp, lam = *)
(* p, with the rings a at a type variable P. Free: the field qb:A ring, N,   *)
(* sp, p; the rings b have the type C.                                       *)
(* ========================================================================= *)

let mltt_es0_tm =
 `!(a:P ring) j al chi.
      DVR a /\ maximal_ideal a j /\ adically_complete a j /\
      FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
      ring_of_num a p IN j /\
      ring_homomorphism (gamma0_hecke_algebra N sp,a) chi /\
      (!l. al l = chi (heckerest N (hecke l 2)))
      ==> ?(b:C ring) hh jb (rb:(A->A)->C^2^2).
            ring_homomorphism (a,b) hh /\
            (!x. x IN ring_carrier a /\ hh x = ring_0 b ==> x = ring_0 a) /\
            (!x. x IN ring_carrier a /\ ring_unit b (hh x)
                 ==> ring_unit a x) /\
            finite_algebra (a,b) hh /\
            DVR b /\ maximal_ideal b jb /\ adically_complete b jb /\
            FINITE(ring_carrier(quotient_ring b jb)) /\ ring_char b = 0 /\
            galois_rep_adic (subfield_generated (qb:A ring) {},qb) I b jb rb /\
            (!l v m f.
                prime l /\ ~(l divides N) /\ ~(l IN sp) /\
                valuation_lies_over qb (v,m) l /\
                is_frobenius_at (subfield_generated qb {},qb) I (v,m) l f
                ==> ring_matrix_trace b (rb f) = hh (al l) /\
                    ring_matrix_det b (rb f) = ring_of_num b l) /\
            (!l. prime l /\ ~(l divides N) /\ ~(l = p)
                 ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                       (general_linear_group b) rb l)`;;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_inputs_transport_saved_interface;;
type_invention_error := ml_inputs_transport_saved_tie;;
