(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: AUTOMORPHISMS.              *)
(*                                                                           *)
(* The vocabulary of FLT/mg_cover_defs.ml (a function field l over an        *)
(* algebraically closed valued field k with a covering of its places by two  *)
(* component charts and m annuli) is extended by the notions that speak of   *)
(* automorphisms: ONE predicate for an automorphism of the covering, of      *)
(* which the inertial maps are a special case. Nothing here is special to    *)
(* modular curves. The theorems on these notions are in                      *)
(* FLT/mg_cover_group.ml.                                                    *)
(*                                                                           *)
(* AN AUTOMORPHISM OF THE COVERING.                                          *)
(*   curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)      *)
(*     (w2,r2) (dom2,pm2) m adom (xs,xt) sw (ph1,ph2,pe) (sg,tg)             *)
(* sg is a ring automorphism of l over the ring automorphism tg of k         *)
(* (sg (h c) = h (tg c)), tg keeps the absolute value, and the pair maps the *)
(* covering to itself:                                                       *)
(*  - ph1 and ph2 are ring automorphisms of the residue curve fb that act on *)
(*    its constants as tg does (ph (s a) = s (tg a)). TWO maps, because each *)
(*    chart has its own identification r1, r2 of its residue field with fb;  *)
(*    ph1 belongs to the residues of the first chart and ph2 to those of the *)
(*    second. An automorphism that acts through the constants alone (a       *)
(*    Galois automorphism of k) has ph1 = ph2.                               *)
(*  - pe is a one to one map of the crossings {e | e < m} into themselves,   *)
(*    and sg maps the annulus e into the annulus pe e.                       *)
(*  - sw = F (the charts are kept): sg maps the integers w1 into w1 and w2   *)
(*    into w2 with r1 (sg f) = ph1 (r1 f) and r2 (sg f) = ph2 (r2 f); the    *)
(*    domains to themselves with pm1 (sg P) = ph1 (pm1 P) and pm2 (sg P) =   *)
(*    ph2 (pm2 P); and the nodes: xs (pe e) = ph1 (xs e), xt (pe e) =        *)
(*    ph2 (xt e).                                                            *)
(*  - sw = T (the charts are swapped): sg maps w1 into w2 and w2 into w1     *)
(*    with r2 (sg f) = ph1 (r1 f) and r1 (sg f) = ph2 (r2 f); dom1 into dom2 *)
(*    and dom2 into dom1 with the place maps likewise; and the nodes:        *)
(*    xt (pe e) = ph1 (xs e), xs (pe e) = ph2 (xt e).                        *)
(* THE DEPTH IS NOT A CLAUSE. The predicate asks only that the annulus e is  *)
(* carried into the annulus pe e; it does not mention the annulus            *)
(* parameters. For a covering the depth of the places then follows from the  *)
(* clauses on the charts and the attachment of the annuli                    *)
(* (FLT/mg_cover_group.ml): without a swap abv (t1 (pe e) at sg P) =         *)
(* abv (t1 e at                                                              *)
(* P) (CURVE_COVER_AUTOMORPHISM_DEPTH); with a swap the annulus is turned    *)
(* over, abv (t2 (pe e) at sg P) = abv (t1 e at P), so that the depths of P  *)
(* and of sg P add up to the width (CURVE_COVER_AUTOMORPHISM_DEPTH_SWAP).    *)
(* In particular it is not asked that sg fixes an annulus parameter (the     *)
(* parameters of an annulus need not be defined over the field fixed by the  *)
(* automorphisms in question).                                               *)
(*                                                                           *)
(* THE INERTIAL MAPS are the automorphisms with sw = F, ph1 = ph2 = I and    *)
(* pe = I: the residue maps, the place maps and every annulus are kept.      *)
(* CURVE_COVER_AUTOMORPHISM_INERTIAL writes the ten clauses out; they do not *)
(* mention xs, xt.                                                           *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 13 theorems of this file are kept.   *)

let mg_cover_group_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_defs.ml";;
type_invention_error := true;;

let mg_cover_group_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* An automorphism of the covering: sw says whether the two charts are       *)
(* swapped, ph1 and ph2 are the maps on the residues of the first and of     *)
(* the second chart, pe is the map on the crossings.                         *)
(* ------------------------------------------------------------------------- *)

let curve_cover_automorphism = new_definition
 `curve_cover_automorphism (k:A ring,l:B ring) (h:A->B)
        (v:A->bool,abv:A->real) (fb:C ring,s:A->C)
        (w1:B->bool,r1:B->C)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (w2:B->bool,r2:B->C)
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (m:num) (adom:num->(B->bool)->bool)
        (xs:num->C->bool,xt:num->C->bool)
        (sw:bool) (ph1:C->C,ph2:C->C,pe:num->num)
        (sg:B->B,tg:A->A) <=>
        ring_automorphism l sg /\ ring_automorphism k tg /\
        (!c. c IN ring_carrier k ==> sg(h c) = h(tg c)) /\
        (!c. c IN ring_carrier k ==> abv(tg c) = abv c) /\
        ring_automorphism fb ph1 /\ ring_automorphism fb ph2 /\
        (!a. a IN v ==> ph1(s a) = s(tg a)) /\
        (!a. a IN v ==> ph2(s a) = s(tg a)) /\
        (!e. e < m ==> pe e < m) /\
        (!e e'. e < m /\ e' < m /\ pe e = pe e' ==> e = e') /\
        (!e P. e < m /\ P IN adom e ==> IMAGE sg P IN adom (pe e)) /\
        (if sw
         then
          (!f. f IN w1 ==> sg f IN w2 /\ r2(sg f) = ph1(r1 f)) /\
          (!f. f IN w2 ==> sg f IN w1 /\ r1(sg f) = ph2(r2 f)) /\
          (!P. P IN dom1
               ==> IMAGE sg P IN dom2 /\
                   pm2(IMAGE sg P) = IMAGE ph1 (pm1 P)) /\
          (!P. P IN dom2
               ==> IMAGE sg P IN dom1 /\
                   pm1(IMAGE sg P) = IMAGE ph2 (pm2 P)) /\
          (!e. e < m
               ==> xt (pe e) = IMAGE ph1 (xs e) /\
                   xs (pe e) = IMAGE ph2 (xt e))
         else
          (!f. f IN w1 ==> sg f IN w1 /\ r1(sg f) = ph1(r1 f)) /\
          (!f. f IN w2 ==> sg f IN w2 /\ r2(sg f) = ph2(r2 f)) /\
          (!P. P IN dom1
               ==> IMAGE sg P IN dom1 /\
                   pm1(IMAGE sg P) = IMAGE ph1 (pm1 P)) /\
          (!P. P IN dom2
               ==> IMAGE sg P IN dom2 /\
                   pm2(IMAGE sg P) = IMAGE ph2 (pm2 P)) /\
          (!e. e < m
               ==> xs (pe e) = IMAGE ph1 (xs e) /\
                   xt (pe e) = IMAGE ph2 (xt e)))`;;

(* ------------------------------------------------------------------------- *)
(* Unfolding: the automorphisms that keep the charts, those that swap them,  *)
(* the inertial maps.                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_AUTOMORPHISM_KEEP = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w1 r1 dom1 pm1 w2 r2 dom2 pm2 m
    adom xs xt ph1 ph2 pe sg tg.
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       F (ph1,ph2,pe) (sg,tg) <=>
     ring_automorphism l sg /\ ring_automorphism k tg /\
     (!c. c IN ring_carrier k ==> sg(h c) = h(tg c)) /\
     (!c. c IN ring_carrier k ==> abv(tg c) = abv c) /\
     ring_automorphism fb ph1 /\ ring_automorphism fb ph2 /\
     (!a. a IN v ==> ph1(s a) = s(tg a)) /\
     (!a. a IN v ==> ph2(s a) = s(tg a)) /\
     (!e. e < m ==> pe e < m) /\
     (!e e'. e < m /\ e' < m /\ pe e = pe e' ==> e = e') /\
     (!e P. e < m /\ P IN adom e ==> IMAGE sg P IN adom (pe e)) /\
     (!f. f IN w1 ==> sg f IN w1 /\ r1(sg f) = ph1(r1 f)) /\
     (!f. f IN w2 ==> sg f IN w2 /\ r2(sg f) = ph2(r2 f)) /\
     (!P. P IN dom1
          ==> IMAGE sg P IN dom1 /\
              pm1(IMAGE sg P) = IMAGE ph1 (pm1 P)) /\
     (!P. P IN dom2
          ==> IMAGE sg P IN dom2 /\
              pm2(IMAGE sg P) = IMAGE ph2 (pm2 P)) /\
     (!e. e < m
          ==> xs (pe e) = IMAGE ph1 (xs e) /\
              xt (pe e) = IMAGE ph2 (xt e))`,
  REWRITE_TAC[curve_cover_automorphism]);;

let CURVE_COVER_AUTOMORPHISM_SWAP = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w1 r1 dom1 pm1 w2 r2 dom2 pm2 m
    adom xs xt ph1 ph2 pe sg tg.
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       T (ph1,ph2,pe) (sg,tg) <=>
     ring_automorphism l sg /\ ring_automorphism k tg /\
     (!c. c IN ring_carrier k ==> sg(h c) = h(tg c)) /\
     (!c. c IN ring_carrier k ==> abv(tg c) = abv c) /\
     ring_automorphism fb ph1 /\ ring_automorphism fb ph2 /\
     (!a. a IN v ==> ph1(s a) = s(tg a)) /\
     (!a. a IN v ==> ph2(s a) = s(tg a)) /\
     (!e. e < m ==> pe e < m) /\
     (!e e'. e < m /\ e' < m /\ pe e = pe e' ==> e = e') /\
     (!e P. e < m /\ P IN adom e ==> IMAGE sg P IN adom (pe e)) /\
     (!f. f IN w1 ==> sg f IN w2 /\ r2(sg f) = ph1(r1 f)) /\
     (!f. f IN w2 ==> sg f IN w1 /\ r1(sg f) = ph2(r2 f)) /\
     (!P. P IN dom1
          ==> IMAGE sg P IN dom2 /\
              pm2(IMAGE sg P) = IMAGE ph1 (pm1 P)) /\
     (!P. P IN dom2
          ==> IMAGE sg P IN dom1 /\
              pm1(IMAGE sg P) = IMAGE ph2 (pm2 P)) /\
     (!e. e < m
          ==> xt (pe e) = IMAGE ph1 (xs e) /\
              xs (pe e) = IMAGE ph2 (xt e))`,
  REWRITE_TAC[curve_cover_automorphism]);;

let CURVE_COVER_AUTOMORPHISM_INERTIAL = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w1 r1 dom1 pm1 w2 r2 dom2 pm2 m
    adom xs xt sg tg.
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       F (I,I,I) (sg,tg) <=>
     ring_automorphism l sg /\ ring_automorphism k tg /\
     (!c. c IN ring_carrier k ==> sg(h c) = h(tg c)) /\
     (!c. c IN ring_carrier k ==> abv(tg c) = abv c) /\
     (!a. a IN v ==> s(tg a) = s a) /\
     (!f. f IN w1 ==> sg f IN w1 /\ r1(sg f) = r1 f) /\
     (!f. f IN w2 ==> sg f IN w2 /\ r2(sg f) = r2 f) /\
     (!P. P IN dom1 ==> IMAGE sg P IN dom1 /\ pm1(IMAGE sg P) = pm1 P) /\
     (!P. P IN dom2 ==> IMAGE sg P IN dom2 /\ pm2(IMAGE sg P) = pm2 P) /\
     (!e P. e < m /\ P IN adom e ==> IMAGE sg P IN adom e)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_cover_automorphism; RING_AUTOMORPHISM_I; I_THM;
              IMAGE_I] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

let CURVE_COVER_AUTOMORPHISM_PAIR = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w1 r1 dom1 pm1 w2 r2 dom2 pm2 m
    adom xs xt sw ph1 ph2 pe sg tg.
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       sw (ph1,ph2,pe) (sg,tg)
     ==> ring_automorphism l sg /\ ring_automorphism k tg /\
         (!c. c IN ring_carrier k ==> sg(h c) = h(tg c)) /\
         (!c. c IN ring_carrier k ==> abv(tg c) = abv c) /\
         ring_automorphism fb ph1 /\ ring_automorphism fb ph2 /\
         (!a. a IN v ==> ph1(s a) = s(tg a)) /\
         (!a. a IN v ==> ph2(s a) = s(tg a)) /\
         (!e. e < m ==> pe e < m) /\
         (!e e'. e < m /\ e' < m /\ pe e = pe e' ==> e = e') /\
         (!e P. e < m /\ P IN adom e ==> IMAGE sg P IN adom (pe e))`,
  REWRITE_TAC[curve_cover_automorphism] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

the_interface := mg_cover_group_defs_saved_interface;;
type_invention_error := mg_cover_group_defs_saved_tie;;
