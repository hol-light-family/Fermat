(* Pruned for this repository: none of the 5 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/curveresidue.ml";;
needs "FLT/curvedivisor.ml";;

(* ------------------------------------------------------------------------- *)
(* The annulus structure                                                     *)
(* ------------------------------------------------------------------------- *)

(* Properties of v stay hypotheses of the theorems.                          *)
let curve_annulus = new_definition
 `curve_annulus (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                (dom:(B->bool)->bool,t:B,q:A) <=>
  (!P. P IN dom ==> curve_place (k,l) h P) /\
  t IN ring_carrier l /\
  q IN v /\ (q = ring_0 k \/ ~(ring_inv k q IN v)) /\
  (!P. P IN dom
       ==> curve_place_degree (k,l) h P = 1 /\ t IN P /\
           curve_eval (k,l) h P t IN v /\
           ~(ring_inv k (curve_eval (k,l) h P t) IN v) /\
           ~(curve_eval (k,l) h P t = ring_0 k) /\
           ?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
               q = ring_mul k (curve_eval (k,l) h P t) m) /\
  (!c. c IN v /\ ~(ring_inv k c IN v) /\ ~(c = ring_0 k) /\
       (?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
            q = ring_mul k c m)
       ==> ?!P. P IN dom /\ curve_eval (k,l) h P t = c) /\
  (!P. P IN dom
       ==> curve_ord l P (ring_sub l t (h (curve_eval (k,l) h P t))) = &1) /\
  (!f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
       (!P. P IN dom ==> curve_ord l P f = &0)
       ==> ?m c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                 !P. P IN dom
                     ==> let u = ring_mul k
                                  (ring_mul k (curve_eval (k,l) h P f)
                                              (ring_inv k c))
                                  (group_zpow (unit_group k)
                                    (curve_eval (k,l) h P t) (--m)) in
                         u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v)`;;
