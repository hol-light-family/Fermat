(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

needs "Library/isum.ml";;
needs "FLT/adjointzero.ml";;

(* ------------------------------------------------------------------------- *)
(* Selmer sets. For module homomorphisms res v from X and submodules L v,    *)
(* the x with res v x in L v for all v in S form a submodule                 *)
(* (SUBMODULE_SELMER_SET).                                                   *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_SELMER_SET = prove
 (`!r (X:B group#(A->B->B)) (Y:W->C group#(A->C->C)) (res:W->B->C) L S.
        module r X /\
        (!v. v IN S
             ==> module r (Y v) /\ module_homomorphism r (X,Y v) (res v) /\
                 submodule r (Y v) (L v))
        ==> submodule r X
              {x | x IN group_carrier(FST X) /\
                   !v. v IN S ==> res v x IN L v}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(FST X) /\ !v. v IN S ==> res v x IN L v} =
    INTERS (group_carrier(FST(X:B group#(A->B->B))) INSERT
            {{x | x IN group_carrier(FST X) /\ (res:W->B->C) v x IN L v} |
             v IN S})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; INTERS_INSERT; IN_INTER; INTERS_GSPEC;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBMODULE_INTERS THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(X:B group#(A->B->B))`;
                   `SND(X:B group#(A->B->B))`] SUBMODULE_CARRIER) THEN
    ASM_REWRITE_TAC[PAIR];
    X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(X:B group#(A->B->B))`;
                   `SND(X:B group#(A->B->B))`;
                   `FST((Y:W->C group#(A->C->C)) v)`;
                   `SND((Y:W->C group#(A->C->C)) v)`;
                   `(res:W->B->C) v`; `(L:W->C->bool) v`]
      SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    ASM_SIMP_TAC[PAIR]]);;
