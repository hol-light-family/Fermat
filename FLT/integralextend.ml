(* Pruned for this repository: 3 of the 13 theorems of this file are kept.   *)

needs "Algebra/integral.ml";;
needs "Library/fieldtheory.ml";;
needs "Algebra/completion.ml";;


let INTEGRAL_EXTENSION_EXTEND_HOMOMORPHISM_ALGEBRAICALLY_CLOSED =
  let ie_mnz = prove
 (`!r r' (f:A->B) x.
        ring_monomorphism(r,r') f /\ x IN ring_carrier r /\ ~(x = ring_0 r)
        ==> f x IN ring_carrier r' /\ ~(f x = ring_0 r')`,
  REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  MESON_TAC[RING_0]) in
  let ie_eqm = prove
 (`!(r:A ring) (s:B ring) f g x.
        (!a. a IN ring_carrier r ==> f a = g a)
        ==> (integral_element (r,s) f x <=> integral_element (r,s) g x)`,
  (* ANT/integral.ml *)
  ACCEPT_TAC INTEGRAL_ELEMENT_EQ_MAP) in
  let ie_ifa = prove
 (`!(r:A ring) (l:B ring) h x.
        integral_domain r /\ field_extension(fraction_ring r,l) h /\
        integral_element (r,l)
          (h o ring_fractionate r {a:A | ring_regular r a}) x
        ==> algebraic_over (fraction_ring r,l) h x`,
  (* ANT/integral.ml *)
  ACCEPT_TAC INTEGRAL_FRACTION_RING_ALGEBRAIC) in
  let ie_falg = prove
 (`!d e (j:A->B).
        integral_domain e /\ integral_extension (d,e) j /\
        ring_monomorphism (d,e) j
        ==> ?jF. algebraic_extension (fraction_ring d,fraction_ring e) jF /\
                 !x. x IN ring_carrier d
                     ==> jF (ring_fractionate d {a | ring_regular d a} x) =
                         ring_fractionate e {a | ring_regular e a} (j x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(d:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_DOMAIN_MONOMORPHIC_PREIMAGE]; ALL_TAC] THEN
  MP_TAC(ISPEC `e:B ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPEC `d:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `field(fraction_ring(d:A ring)) /\ field(fraction_ring(e:B ring))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[FRACTION_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [integral_extension]) THEN
  MP_TAC(ISPECL [`d:A ring`; `fraction_ring(e:B ring)`;
                 `ring_fractionate e {a:B | ring_regular e a} o (j:A->B)`]
    FRACTION_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `e:B ring` THEN
      ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN ring_carrier d /\ ~(x = ring_0 d)` STRIP_ASSUME_TAC
      THENL [ASM_SMT_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
      ASM_SIMP_TAC[FIELD_UNIT; o_THM] THEN MATCH_MP_TAC ie_mnz THEN
      EXISTS_TAC `e:B ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ie_mnz THEN EXISTS_TAC `d:A ring` THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[o_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `jF:(A#A->bool)->(B#B->bool)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `jF:(A#A->bool)->(B#B->bool)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `field_extension (fraction_ring d,fraction_ring e)
                    (jF:(A#A->bool)->(B#B->bool))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier e
        ==> algebraic_over (fraction_ring d,fraction_ring e)
              (jF:(A#A->bool)->(B#B->bool))
              (ring_fractionate e {a:B | ring_regular e a} b)`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:B` THEN DISCH_TAC THEN MATCH_MP_TAC ie_ifa THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`d:A ring`; `fraction_ring(e:B ring)`;
                   `(jF:(A#A->bool)->(B#B->bool)) o
                    ring_fractionate d {a:A | ring_regular d a}`;
                   `ring_fractionate e {a:B | ring_regular e a} o (j:A->B)`;
                   `ring_fractionate e {a:B | ring_regular e a} b`]
      ie_eqm) THEN
    ASM_SIMP_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `e:B ring` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SMT_TAC[integral_extension]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[algebraic_extension] THEN
  X_GEN_TAC `z:B#B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`e:B ring`; `fraction_ring(e:B ring)`;
                 `ring_fractionate e {a:B | ring_regular e a}`;
                 `(\i:num. (z:B#B->bool))`; `{0}`]
    FRACTION_FIELD_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; FINITE_SING; IN_SING;
                  FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `ring_fractionate e {a:B | ring_regular e a} a IN
    ring_carrier(fraction_ring e)`
  ASSUME_TAC THENL [ASM_SMT_TAC[algebraic_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`e:B ring`; `fraction_ring(e:B ring)`;
                 `ring_fractionate e {a:B | ring_regular e a}`; `c:B`]
    ie_mnz) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`fraction_ring(e:B ring)`;
                 `ring_fractionate e {a:B | ring_regular e a} a`;
                 `ring_fractionate e {a:B | ring_regular e a} c`;
                 `z:B#B->bool`] FIELD_DIV_EQ_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ALGEBRAIC_OVER_DIV THEN ASM_SIMP_TAC[]) in
  let ie_dom = prove
 (`!d e (j:A->B) (k:C ring) g.
        integral_domain e /\ integral_extension (d,e) j /\
        ring_monomorphism (d,e) j /\ algebraically_closed_field k /\
        ring_monomorphism (d,k) g
        ==> ?psi. ring_homomorphism (e,k) psi /\
                  !x. x IN ring_carrier d ==> psi (j x) = g x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(d:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_DOMAIN_MONOMORPHIC_PREIMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`d:A ring`; `e:B ring`; `j:A->B`] ie_falg) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `jF:(A#A->bool)->(B#B->bool)` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`d:A ring`; `k:C ring`; `g:A->C`] FRACTION_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; FIELD_UNIT] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier d /\ ~(x = ring_0 d)` STRIP_ASSUME_TAC
    THENL [ASM_SMT_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
    MATCH_MP_TAC ie_mnz THEN EXISTS_TAC `d:A ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `gF:(A#A->bool)->C` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`fraction_ring(d:A ring)`; `fraction_ring(e:B ring)`;
                 `k:C ring`; `jF:(A#A->bool)->(B#B->bool)`;
                 `gF:(A#A->bool)->C`]
    ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(B#B->bool)->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `(t:(B#B->bool)->C) o ring_fractionate e {a:B | ring_regular e a}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring(e:B ring)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_FRACTIONATE];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM]] THEN
  SUBGOAL_THEN
   `ring_fractionate d {a:A | ring_regular d a} x IN
    ring_carrier(fraction_ring d)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `d:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_fractionate e {a:B | ring_regular e a} ((j:A->B) x) =
    (jF:(A#A->bool)->(B#B->bool))
    (ring_fractionate d {a:A | ring_regular d a} x)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]) in
  let ie_ker = prove
 (`!r s (h:A->B) q.
        ring_homomorphism(r,s) h /\ ring_ideal s q
        ==> ring_kernel(r,quotient_ring s q) (ring_coset s q o h) =
            {a | a IN ring_carrier r /\ h a IN q}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `q:B->bool`] RING_KERNEL_RING_COSET) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM; o_THM; SUBSET;
                  FORALL_IN_IMAGE] THEN
  SMT_TAC[]) in
  prove
 (`!r s (h:A->B) (k:C ring) chi.
        integral_extension (r,s) h /\ algebraically_closed_field k /\
        ring_homomorphism (r,k) chi /\
        ring_kernel (r,s) h SUBSET ring_kernel (r,k) chi
        ==> ?psi. ring_homomorphism (s,k) psi /\
                  !x. x IN ring_carrier r ==> psi (h x) = chi x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `P = ring_kernel(r,k) (chi:A->C)` THEN
  SUBGOAL_THEN `prime_ideal r (P:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC PRIME_IDEAL_RING_KERNEL THEN
    ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `P:A->bool`]
    LYING_OVER_INTEGRAL_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_ideal s (q:B->bool) /\ ring_ideal r (P:A->bool)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,quotient_ring s q)
                  (ring_coset s q o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier r
                    ==> ring_coset r P x IN
                        ring_carrier(quotient_ring r (P:A->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring s (q:B->bool)`;
                 `ring_coset s q o (h:A->B)`]
    RING_MONOMORPHISM_QUOTIENT_LIFT_KERNEL) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `chi:A->C`]
    RING_MONOMORPHISM_QUOTIENT_LIFT_KERNEL) THEN
  ASM_SIMP_TAC[ie_ker] THEN
  ABBREV_TAC `g = ring_quotient_lift r P (chi:A->C)` THEN
  ABBREV_TAC `j = ring_quotient_lift r P (ring_coset s q o (h:A->B))` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`quotient_ring r (P:A->bool)`; `quotient_ring s (q:B->bool)`;
                 `j:(A->bool)->(B->bool)`; `k:C ring`; `g:(A->bool)->C`]
    ie_dom) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_QUOTIENT_RING] THEN
    MATCH_MP_TAC INTEGRAL_EXTENSION_QUOTIENT_RING_ALT THEN
    EXISTS_TAC `h:A->B` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; o_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:(B->bool)->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(psi:(B->bool)->C) o ring_coset s q` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_ring s (q:B->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_coset r P (x:A)`) THEN
    ASM_SIMP_TAC[o_THM]]);;


let FINITE_ALGEBRA_EXTEND_HOMOMORPHISM_SUBALGEBRA = prove
 (`!r a (f:A->B) c (k:C ring) g.
        finite_algebra (r,a) f /\
        IMAGE f (ring_carrier r) SUBSET ring_carrier(subring_generated a c) /\
        algebraically_closed_field k /\
        ring_homomorphism (subring_generated a c,k) g
        ==> ?psi. ring_homomorphism (a,k) psi /\
                  !x. x IN ring_carrier(subring_generated a c)
                      ==> psi x = g x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated a (c:B->bool)`; `a:B ring`; `I:B->B`;
                 `k:C ring`; `g:B->C`]
    INTEGRAL_EXTENSION_EXTEND_HOMOMORPHISM_ALGEBRAICALLY_CLOSED) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[integral_extension] THEN CONJ_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_OVER_SUBRING THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `f:A->B`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
    ASM_SIMP_TAC[integral_extension];
    REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM; I_THM] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; SUBRING_GENERATED]]);;


let FINITE_ALGEBRA_HOMOMORPHISM_SUBFIELD_GENERATED_FINITE = prove
 (`!r s (f:A->B) e k (i:C->D) (chi:B->D).
     finite_algebra (r,s) f /\ field_extension (e,k) i /\
     ring_homomorphism (s,k) chi /\
     (!x. x IN ring_carrier r ==> chi (f x) IN IMAGE i (ring_carrier e))
     ==> finite_extension
           (e,subfield_generated k (IMAGE i (ring_carrier e) UNION
                                    IMAGE chi (ring_carrier s))) i`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
  REWRITE_TAC[integral_extension] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FINITE_ALGEBRA_RING_SPAN]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`(chi:B->D) o (f:A->B)`; `i:C->D`; `r:A ring`; `e:C ring`;
                 `k:D ring`] RING_HOMOMORPHISM_MONOMORPHISM_FACTOR) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; FIELD_EXTENSION_IMP_MONOMORPHISM];
    DISCH_THEN(X_CHOOSE_THEN `g:A->C` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `finite_extension (e:C ring,subring_generated (k:D ring)
       (IMAGE (i:C->D) (ring_carrier e) UNION IMAGE (chi:B->D) b)) i`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `e:C ring`; `k:D ring`; `g:A->C`; `i:C->D`;
                   `(chi:B->D) y`] INTEGRAL_ELEMENT_MINIMAL_POLYNOMIAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN_ALT THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `s:B ring`; `f:A->B`; `I:A->A`] THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; o_THM; I_THM] THEN
    REPEAT CONJ_TAC THEN
    TRY(ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; o_THM; SUBSET;
                      FIELD_EXTENSION_IMP_HOMOMORPHISM]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (chi:B->D) (ring_carrier s) SUBSET
    ring_carrier(subring_generated (k:D ring)
       (IMAGE (i:C->D) (ring_carrier e) UNION IMAGE chi b))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A->B`; `chi:B->D`; `r:A ring`; `s:B ring`; `k:D ring`;
                   `b:B->bool`] RING_SPAN_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ring_carrier(subring_generated (k:D ring)
        (IMAGE ((chi:B->D) o (f:A->B)) (ring_carrier r) UNION
         IMAGE chi b))` THEN
    REWRITE_TAC[RING_SPAN_SUBSET_SUBRING_GENERATED] THEN
    MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
    MATCH_MP_TAC(SET_RULE
     `(s:D->bool) SUBSET u ==> s UNION t SUBSET u UNION t`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (k:D ring)
      (IMAGE (i:C->D) (ring_carrier e) UNION
       IMAGE (chi:B->D) (ring_carrier s)) =
    subring_generated k (IMAGE i (ring_carrier e) UNION IMAGE chi b)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[RINGS_EQ; CONJUNCT2 SUBFIELD_GENERATED;
              CONJUNCT2 SUBRING_GENERATED] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_IMP_SUBSET; FINITE_IMP_FIELD_EXTENSION];
      REWRITE_TAC[subfield_of; SUBRING_SUBRING_GENERATED;
                  SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
      ASM_SMT_TAC[finite_extension; field_extension]];
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `IMAGE (i:C->D) (ring_carrier e) UNION
                  IMAGE (chi:B->D) (ring_carrier s)` THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
      REWRITE_TAC[UNION_SUBSET] THEN
      ASM_SMT_TAC[FIELD_EXTENSION_IMP_SUBSET; ring_homomorphism];
      MATCH_MP_TAC SUBFIELD_IMP_SUBRING_OF THEN
      MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
      ASM_SMT_TAC[field_extension]]]);;
