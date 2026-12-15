(* Pruned for this repository: none of the 9 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/curveprolong.ml";;
needs "FLT/curvetransport.ml";;
needs "FLT/curvealgcompositum.ml";;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let residue_disc_coord = new_definition
 `residue_disc_coord (k:A ring,l:B ring) (h:A->B) (v:A->bool)
               (fb:C ring,s:A->C) (w:B->bool,r:B->C) (q:C->bool)
               (d:(B->bool)->bool) (z:B) <=>
  (!P. P IN d
       ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1 /\
           z IN P /\ curve_eval (k,l) h P z IN v /\
           (curve_eval (k,l) h P z = ring_0 k \/
            ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
  z IN w /\ curve_ord fb q (r z) = &1 /\
  (!c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
       ==> ?!P. P IN d /\ curve_eval (k,l) h P z = c) /\
  (!P. P IN d
       ==> curve_ord l P (ring_sub l z (h(curve_eval (k,l) h P z))) = &1) /\
  (!f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
       (!P. P IN d ==> curve_ord l P f = &0)
       ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
               !P. P IN d
                   ==> ~(curve_eval (k,l) h P f = ring_0 k) /\
                       ring_div k (curve_eval (k,l) h P f) c IN v /\
                       ring_div k c (curve_eval (k,l) h P f) IN v)`;;

let residue_disc_pointwise = new_definition
 `residue_disc_pointwise (k:A ring,l:B ring) (h:A->B) (v:A->bool)
               (fb:C ring,s:A->C) (w:B->bool,r:B->C) (q:C->bool)
               (d:(B->bool)->bool) <=>
  !P. P IN d /\ curve_place_degree (k,l) h P = 1
      ==> !f. f IN w /\ (!P'. P' IN d ==> f IN P')
              ==> r f IN q /\ curve_eval (k,l) h P f IN v /\
                  (r f = s(curve_eval (k,l) h P f) \/
                   ~(ring_inv fb (ring_sub fb (s(curve_eval (k,l) h P f)) (r f))
                     IN q))`;;

let residue_disc_degree = new_definition
 `residue_disc_degree (k:A ring,l:B ring) (h:A->B) (v:A->bool)
               (fb:C ring,s:A->C) (w:B->bool,r:B->C) (q:C->bool)
               (d:(B->bool)->bool) <=>
  !g. g IN w /\ ~(r g = ring_0 fb)
      ==> !e:(B->bool)frag.
            (!P. P IN d ==> dest_frag e P = curve_ord l P g) /\
            (!P. ~(P IN d) ==> dest_frag e P = &0)
            ==> isum (frag_support e) (dest_frag e) = curve_ord fb q (r g)`;;

let residue_disc = new_definition
 `residue_disc (k:A ring,l:B ring) (h:A->B) (v:A->bool)
               (fb:C ring,s:A->C) (w:B->bool,r:B->C) (q:C->bool)
               (d:(B->bool)->bool) (z:B) <=>
  residue_disc_coord (k,l) h v (fb,s) (w,r) q d z /\
  residue_disc_pointwise (k,l) h v (fb,s) (w,r) q d /\
  residue_disc_degree (k,l) h v (fb,s) (w,r) q d`;;

let component_chart = new_definition
 `component_chart (k:A ring,l:B ring) (h:A->B) (v:A->bool)
               (fb:C ring,s:A->C) (w:B->bool,r:B->C)
               (dom:(B->bool)->bool,nodes:(C->bool)->bool,
                pm:(B->bool)->(C->bool)) <=>
  regular_prolongation (k,l) h v (fb,s) (w,r) /\
  (!P. P IN dom ==> curve_place (k,l) h P) /\
  FINITE nodes /\
  (!q. q IN nodes ==> curve_place (subfield_generated fb (IMAGE s v),fb) I q) /\
  (!P. curve_place (k,l) h P
       ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
  (!P. P IN dom ==> ~(pm P IN nodes)) /\
  (!P. P IN dom /\ curve_place_degree (k,l) h P = 1
       ==> !f. f IN w /\ (!P'. P' IN dom /\ pm P' = pm P ==> f IN P')
               ==> r f IN pm P /\ curve_eval (k,l) h P f IN v /\
                   (r f = s(curve_eval (k,l) h P f) \/
                    ~(ring_inv fb
                       (ring_sub fb (s(curve_eval (k,l) h P f)) (r f))
                      IN pm P))) /\
  (!g. g IN w /\ ~(r g = ring_0 fb)
       ==> !e:(B->bool)frag.
             (!P. P IN dom ==> dest_frag e P = curve_ord l P g) /\
             (!P. ~(P IN dom) ==> dest_frag e P = &0)
             ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q /\
                     ~(q IN nodes)
                     ==> isum {P | P IN frag_support e /\ pm P = q}
                              (dest_frag e) =
                         curve_ord fb q (r g))`;;
