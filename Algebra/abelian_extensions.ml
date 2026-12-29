(* ========================================================================= *)
(* Abelian extensions inside a Galois extension: the forms of the theorems   *)
(* of Library/galois.ml on finite_abelian_subfields and                      *)
(* maximal_abelian_subfield that the proof uses, for a Galois extension l of *)
(* k (possibly infinite). The theorems of Library/galois.ml of the same      *)
(* names without _ALT assume less or state more.                             *)
(*                                                                           *)
(* The union maximal_abelian_subfield(k,l) h of the finite abelian           *)
(* subextensions is Galois over k with abelian Galois group and contains     *)
(* every intermediate field that is Galois over k with abelian Galois group  *)
(* (MAXIMAL_ABELIAN_SUBFIELD_ALT). Two elements of a Galois group commute on *)
(* any finite subextension whose own group is abelian                        *)
(* (GALOIS_GROUP_COMMUTE_ON_ABELIAN_SUBFIELD_ALT); the finite Galois         *)
(* subfields of the maximal abelian extension are finite abelian             *)
(* subextensions (FINITE_GALOIS_SUBFIELDS_MAXIMAL_ABELIAN_ALT); and for a    *)
(* finite Galois e the fixed field of the derived subgroup of Gal(e/k) is a  *)
(* finite abelian subextension over which e has Galois group the derived     *)
(* subgroup (FINITE_ABELIAN_SUBFIELDS_FIXED_FIELD_DERIVED_ALT). An           *)
(* isomorphism of the top field carries the finite abelian subextensions to  *)
(* those of the image (FINITE_ABELIAN_SUBFIELDS_TRANSPORT_ALT). When k has n *)
(* n-th roots of unity, adjoining an n-th root of an element of k gives a    *)
(* finite abelian subextension (KUMMER_ROOT_FINITE_ABELIAN_SUBFIELDS_ALT),   *)
(* so such roots lie in the maximal abelian extension                        *)
(* (KUMMER_ROOT_IN_MAXIMAL_ABELIAN_SUBFIELD_ALT).                            *)
(* ========================================================================= *)

needs "Multivariate/infinite_galois.ml";;

(* ------------------------------------------------------------------------- *)
(* Elements of a Galois group commute on a finite subextension whose own     *)
(* Galois group is abelian.                                                  *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_COMMUTE_ON_ABELIAN_SUBFIELD_ALT = prove
 (`!(h:A->B) k l e f g x.
        galois_extension(k,l) h /\ e IN finite_galois_subfields(k,l) h /\
        abelian_group(galois_group(k,subfield_generated l e) h) /\
        f IN group_carrier(galois_group(k,l) h) /\
        g IN group_carrier(galois_group(k,l) h) /\ x IN e
        ==> f(g x) = g(f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS) THEN
  ASM_REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\y:B. if y IN e then f y else y`; `\y:B. if y IN e then g y else y`]) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`f:B->B`; `g:B->B`] th) THEN
                          MP_TAC(SPECL [`g:B->B`; `f:B->B`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GALOIS_GROUP] THEN
  DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN ASM_REWRITE_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* A finite Galois subfield of an intermediate field is one of the top       *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED_ALT = prove
 (`!(h:A->B) k l s e.
        s subfield_of l /\ e SUBSET s
        ==> (e IN finite_galois_subfields(k,subfield_generated l s) h <=>
             e IN finite_galois_subfields(k,l) h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN
  ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ] THEN
  ASM_CASES_TAC `(e:B->bool) subfield_of l` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED] THEN
  ASM_SIMP_TAC[SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`]);;

let SUBFIELD_GENERATED_SUBFIELD_GENERATED_SUBSET = prove
 (`!(l:B ring) X e.
        field l /\ e subfield_of l /\
        e SUBSET ring_carrier(subfield_generated l X)
        ==> subfield_generated (subfield_generated l X) e =
            subfield_generated l e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `subfield_generated l (X:B->bool) =
                subfield_generated l (ring_carrier(subfield_generated l X))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
               SUBFIELD_SUBFIELD_GENERATED] THEN
  AP_TERM_TAC THEN ASM SET_TAC[]);;

let FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED_GEN = prove
 (`!(h:A->B) k l X e.
        field l /\ e SUBSET ring_carrier(subfield_generated l X)
        ==> (e IN finite_galois_subfields(k,subfield_generated l X) h <=>
             e IN finite_galois_subfields(k,l) h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `subfield_generated l (X:B->bool) =
                subfield_generated l (ring_carrier(subfield_generated l X))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED_ALT THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The maximal abelian extension.                                            *)
(* ------------------------------------------------------------------------- *)

let MAXIMAL_ABELIAN_SUBFIELD_ALT = prove
 (`!(h:A->B) k l.
        galois_extension(k,l) h
        ==> maximal_abelian_subfield(k,l) h subfield_of l /\
            IMAGE h (ring_carrier k) SUBSET maximal_abelian_subfield(k,l) h /\
            galois_extension
             (k,subfield_generated l (maximal_abelian_subfield(k,l) h)) h /\
            abelian_group
             (galois_group
               (k,subfield_generated l (maximal_abelian_subfield(k,l) h)) h) /\
            !s. s subfield_of l /\ IMAGE h (ring_carrier k) SUBSET s /\
                galois_extension(k,subfield_generated l s) h /\
                abelian_group(galois_group(k,subfield_generated l s) h)
                ==> s SUBSET maximal_abelian_subfield(k,l) h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN finite_abelian_subfields(k,l) (h:A->B)
        ==> e subfield_of l /\ e SUBSET ring_carrier l /\
            IMAGE h (ring_carrier k) SUBSET e`
  ASSUME_TAC THENL
   [SIMP_TAC[IN_FINITE_ABELIAN_SUBFIELDS; IN_FINITE_GALOIS_SUBFIELDS;
             SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `maximal_abelian_subfield(k,l) (h:A->B) subfield_of l`
  ASSUME_TAC THENL
   [REWRITE_TAC[maximal_abelian_subfield] THEN
    MATCH_MP_TAC SUBFIELD_OF_UNIONS_DIRECTED THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      ASM_MESON_TAC[FINITE_ABELIAN_SUBFIELDS_BASE];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`e1:B->bool`; `e2:B->bool`] THEN STRIP_TAC THEN
    EXISTS_TAC
     `ring_carrier(subfield_generated l ((e1:B->bool) UNION e2))` THEN
    ASM_SIMP_TAC[FINITE_ABELIAN_SUBFIELDS_COMPOSITUM] THEN
    MP_TAC(ISPECL [`l:B ring`; `(e1:B->bool) UNION e2`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    SUBGOAL_THEN
     `(e1:B->bool) SUBSET ring_carrier l /\ e2 SUBSET ring_carrier l`
    MP_TAC THENL [ASM_MESON_TAC[]; SET_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier k) SUBSET maximal_abelian_subfield(k,l) h`
  ASSUME_TAC THENL
   [REWRITE_TAC[maximal_abelian_subfield] THEN
    MATCH_MP_TAC(SET_RULE `(s:B->bool) IN u ==> s SUBSET UNIONS u`) THEN
    ASM_SIMP_TAC[FINITE_ABELIAN_SUBFIELDS_BASE];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!x. x IN maximal_abelian_subfield(k,l) (h:A->B)
        ==> ?e. e IN finite_abelian_subfields(k,l) h /\
                e SUBSET maximal_abelian_subfield(k,l) h /\ x IN e`
  ASSUME_TAC THENL
   [REWRITE_TAC[maximal_abelian_subfield; IN_UNIONS] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension
     (k,subfield_generated l (maximal_abelian_subfield(k,l) h)) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_EXTENSION_UNION_FINITE_GALOIS_SUBFIELDS THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[IN_FINITE_ABELIAN_SUBFIELDS];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[abelian_group; el 3 (CONJUNCTS GALOIS_GROUP)] THEN
    MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN maximal_abelian_subfield(k,l) (h:A->B)` THENL
     [FIRST_ASSUM(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC o
        C MP (ASSUME `(y:B) IN maximal_abelian_subfield(k,l) (h:A->B)`) o
        SPEC `y:B` o check (fun th ->
          can (term_match [] `!x:B. x IN maximal_abelian_subfield(k,l) (h:A->B)
             ==> ?e:B->bool. P x e`) (concl th))) THEN
      MATCH_MP_TAC GALOIS_GROUP_COMMUTE_ON_ABELIAN_SUBFIELD_ALT THEN
      MAP_EVERY EXISTS_TAC
       [`h:A->B`; `k:A ring`;
        `subfield_generated l (maximal_abelian_subfield(k,l) (h:A->B))`;
        `e:B->bool`] THEN
      ASM_SIMP_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED_ALT] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_FINITE_ABELIAN_SUBFIELDS] o
        check (fun th -> concl th =
          `(e:B->bool) IN finite_abelian_subfields(k,l) (h:A->B)`)) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(e:B->bool) subfield_of l` ASSUME_TAC THENL
       [ASM_MESON_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
      ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`];
      SUBGOAL_THEN
       `!z:B->B. z IN group_carrier(galois_group(k,subfield_generated l
                   (maximal_abelian_subfield(k,l) (h:A->B))) h) ==> z y = y`
      (fun th -> ASM_SIMP_TAC[th]) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; permutes] THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]]; ALL_TAC] THEN
  X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (s:B->bool)`;
                 `x:B`] FINITE_GALOIS_SUBFIELDS_ELEMENT) THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(e:B->bool) SUBSET s /\ e subfield_of l` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
      check (fun th -> concl th = `(e:B->bool) IN
        finite_galois_subfields(k,subfield_generated l s) (h:A->B)`)) THEN
    ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[maximal_abelian_subfield; IN_UNIONS] THEN
  EXISTS_TAC `e:B->bool` THEN ASM_REWRITE_TAC[IN_FINITE_ABELIAN_SUBFIELDS] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED_ALT]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`galois_group(k,subfield_generated l (s:B->bool)) (h:A->B)`;
    `galois_group(k,subfield_generated l (e:B->bool)) (h:A->B)`;
    `\f:B->B y. if y IN e then f y else y`]
    ABELIAN_GROUP_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (s:B->bool)`;
                 `e:B->bool`] GALOIS_GROUP_RESTRICTION_FINITE_GALOIS) THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
               SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`]);;

(* ------------------------------------------------------------------------- *)
(* The finite Galois subfields of the maximal abelian extension are finite   *)
(* abelian subextensions.                                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_GALOIS_SUBFIELDS_MAXIMAL_ABELIAN_ALT = prove
 (`!(h:A->B) k l e.
        galois_extension(k,l) h /\
        e IN finite_galois_subfields
              (k,subfield_generated l (maximal_abelian_subfield(k,l) h)) h
        ==> e SUBSET maximal_abelian_subfield(k,l) h /\
            e IN finite_abelian_subfields(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    MAXIMAL_ABELIAN_SUBFIELD_ALT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = maximal_abelian_subfield(k,l) (h:A->B)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:B->bool) SUBSET m` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
      check (fun th -> concl th = `(e:B->bool) IN finite_galois_subfields
        (k,subfield_generated l m) (h:A->B)`)) THEN
    ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ];
    ASM_REWRITE_TAC[IN_FINITE_ABELIAN_SUBFIELDS]] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED_ALT]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:B->bool) subfield_of l` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED_ALT;
                  IN_FINITE_GALOIS_SUBFIELDS];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`galois_group(k,subfield_generated l (m:B->bool)) (h:A->B)`;
    `galois_group(k,subfield_generated l (e:B->bool)) (h:A->B)`;
    `\f:B->B y. if y IN e then f y else y`]
    ABELIAN_GROUP_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (m:B->bool)`;
                 `e:B->bool`] GALOIS_GROUP_RESTRICTION_FINITE_GALOIS) THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
               SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`]);;

(* ------------------------------------------------------------------------- *)
(* The fixed field of the derived subgroup of a finite Galois extension is   *)
(* a finite abelian subextension, with Galois group over it the derived      *)
(* subgroup.                                                                 *)
(* ------------------------------------------------------------------------- *)

let FINITE_ABELIAN_SUBFIELDS_FIXED_FIELD_DERIVED_ALT = prove
 (`!(h:A->B) k l e.
        field l /\ e IN finite_galois_subfields(k,l) h
        ==> fixed_field (subfield_generated l e)
              (derived_subgroup(galois_group(k,subfield_generated l e) h))
            IN finite_abelian_subfields(k,l) h /\
            fixed_field (subfield_generated l e)
              (derived_subgroup(galois_group(k,subfield_generated l e) h))
            SUBSET e /\
            group_carrier
             (galois_group
               (subfield_generated (subfield_generated l e)
                 (fixed_field (subfield_generated l e)
                   (derived_subgroup
                     (galois_group(k,subfield_generated l e) h))),
                subfield_generated l e) I) =
            derived_subgroup(galois_group(k,subfield_generated l e) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  ABBREV_TAC `E = subfield_generated l (e:B->bool)` THEN
  ABBREV_TAC `G = galois_group(k,E) (h:A->B)` THEN
  ABBREV_TAC `D = derived_subgroup(G:(B->B)group)` THEN
  ABBREV_TAC `kd = fixed_field E (D:(B->B)->bool)` THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `E:B ring`; `D:(B->B)->bool`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "D" THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[SUBGROUP_DERIVED_SUBGROUP];
    STRIP_TAC] THEN
  SUBGOAL_THEN `(kd:B->bool) SUBSET e /\ kd subfield_of l`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(kd:B->bool) subfield_of E` THEN EXPAND_TAC "E" THEN
    ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_FINITE_ABELIAN_SUBFIELDS; IN_FINITE_GALOIS_SUBFIELDS] THEN
  SUBGOAL_THEN `subfield_generated l (kd:B->bool) = subfield_generated E kd`
  SUBST1_TAC THENL
   [EXPAND_TAC "E" THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED] THEN
    AP_TERM_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:(B->B)->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [UNDISCH_TAC `derived_subgroup (G:(B->B)group) = D` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[NORMAL_SUBGROUP_DERIVED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `E:B ring`; `kd:B->bool`]
    GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_ABELIANNESS) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP_DERIVED_SUBGROUP] THEN
  UNDISCH_TAC `derived_subgroup (G:(B->B)group) = D` THEN
  SIMP_TAC[SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Transport along an isomorphism h of the top field: subfields, the finite  *)
(* abelian subextensions (both ways) and the maximal abelian extension.      *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_GENERATED_TRANSPORT_ISOMORPHISMS_ALT = prove
 (`!(c:B ring) (c':C ring) h h' s.
        field c /\ ring_isomorphisms(c,c') (h,h') /\ s subfield_of c
        ==> IMAGE h s subfield_of c' /\
            ring_carrier(subfield_generated c s) = s /\
            ring_carrier(subfield_generated c' (IMAGE h s)) = IMAGE h s /\
            ring_isomorphisms (subfield_generated c s,
                               subfield_generated c' (IMAGE h s)) (h,h')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (h:B->C) s subfield_of c'` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_MONOMORPHIC_IMAGE THEN
    ASM_MESON_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM;
                  RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC RING_ISOMORPHISMS_BETWEEN_SUBRINGS THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; SUBSET_REFL] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier c` (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]);;

let FINITE_ABELIAN_SUBFIELDS_TRANSPORT_ALT = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e.
        field c /\ ring_isomorphisms(c,c') (h,h') /\
        e IN finite_abelian_subfields (k,c) j
        ==> IMAGE h e IN finite_abelian_subfields (k,c') (h o j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_FINITE_ABELIAN_SUBFIELDS] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_GALOIS_SUBFIELDS_TRANSPORT]; ALL_TAC] THEN
  SUBGOAL_THEN `field(c':C ring) /\ ring_homomorphism(c:B ring,c') h`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `(c:B ring) isomorphic_ring (c':C ring)` MP_TAC THENL
       [REWRITE_TAC[isomorphic_ring] THEN
        ASM_MESON_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM];
        DISCH_THEN(fun th ->
          ASM_MESON_TAC[MATCH_MP ISOMORPHIC_RING_FIELDNESS th])];
      ASM_SMT_TAC[ring_isomorphisms]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  MP_TAC(ISPECL [`j:A->B`; `h:B->C`; `k:A ring`;
                 `subfield_generated c (e:B->bool)`; `c':C ring`]
    GALOIS_EXTENSION_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
               CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_ABELIANNESS o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Kummer extensions: when k has n n-th roots of unity, adjoining an n-th    *)
(* root of an element of k gives a finite abelian subextension.              *)
(* ------------------------------------------------------------------------- *)

let KUMMER_ROOT_FINITE_ABELIAN_SUBFIELDS_ALT = prove
 (`!(k:A ring) (c:B ring) j n y.
        galois_extension(k,c) j /\
        {x | x IN ring_carrier k /\ ring_pow k x n = ring_1 k} HAS_SIZE n /\
        y IN ring_carrier c /\ ring_pow c y n IN IMAGE j (ring_carrier k)
        ==> ring_carrier
              (subfield_generated c (y INSERT IMAGE j (ring_carrier k))) IN
            finite_abelian_subfields(k,c) j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(k:A ring,c:B ring) j /\ field c`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  ABBREV_TAC `s = (y:B) INSERT IMAGE (j:A->B) (ring_carrier k)` THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated c (s:B->bool)`;
                 `y:B`; `n:num`] KUMMER_EXTENSION_ABELIAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_POW_SUBFIELD_GENERATED;
                    SUBFIELD_GENERATED_IDEMPOT] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN SET_TAC[];
      MP_TAC(ISPECL [`c:B ring`; `s:B->bool`]
        SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
      EXPAND_TAC "s" THEN ASM SET_TAC[]];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[IN_FINITE_ABELIAN_SUBFIELDS; IN_FINITE_GALOIS_SUBFIELDS;
                  SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
  MP_TAC(ISPECL [`c:B ring`; `s:B->bool`]
    SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
  UNDISCH_TAC `(s:B->bool) SUBSET ring_carrier c` THEN
  UNDISCH_TAC `(y:B) INSERT IMAGE (j:A->B) (ring_carrier k) = s` THEN
  SET_TAC[]);;

let KUMMER_ROOT_IN_MAXIMAL_ABELIAN_SUBFIELD_ALT = prove
 (`!(k:A ring) (c:B ring) j n y.
        galois_extension(k,c) j /\
        {x | x IN ring_carrier k /\ ring_pow k x n = ring_1 k} HAS_SIZE n /\
        y IN ring_carrier c /\ ring_pow c y n IN IMAGE j (ring_carrier k)
        ==> y IN maximal_abelian_subfield(k,c) j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `n:num`; `y:B`]
    KUMMER_ROOT_FINITE_ABELIAN_SUBFIELDS_ALT) THEN
  ASM_REWRITE_TAC[maximal_abelian_subfield; IN_UNIONS] THEN DISCH_TAC THEN
  EXISTS_TAC `ring_carrier(subfield_generated c
               ((y:B) INSERT IMAGE (j:A->B) (ring_carrier k)))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
  ASM_REWRITE_TAC[IN_INSERT]);;
