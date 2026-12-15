(* Pruned for this repository: the one theorem of this file is not kept;     *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "Multivariate/measure.ml";;
needs "FLT/spectralcarrier.ml";;
needs "FLT/archtypes.ml";;
needs "FLT/productionpins.ml";;
needs "FLT/cuspconstituent.ml";;

(* ------------------------------------------------------------------------- *)
(* The map to the carrier: a member is sent to itself, any other             *)
(* function to 0.                                                            *)
(* ------------------------------------------------------------------------- *)

let spectrum_to_carrier = new_definition
 `spectrum_to_carrier (k:A ring)
     (s:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
     (sg:real)
     (xi:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex)
     (f:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex) =
        if f IN member_submodule k s xi then f else (\x. Cx(&0))`;;

(* ------------------------------------------------------------------------- *)
(* The weighted pairing on s: the integral of a x * cnj(b x) times           *)
(* |det x|^(-sg) for the Haar measure of adelic GL2 restricted to s.         *)
(* ------------------------------------------------------------------------- *)

let spectrum_pairing = new_definition
 `spectrum_pairing (k:A ring)
     (s:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
     (sg:real)
     (a:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex)
     (b:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex) =
        measure_integral
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                  (general_linear_topology (adele_ring k)
                                           (adele_topology k)) m)
           s)
         (\x. a x * cnj(b x) *
              Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg))`;;

(* ------------------------------------------------------------------------- *)
(* The flat of g: y |-> cnj(g(y^-1)) * |det y|^(-sg) on adelic GL2,          *)
(* 0 elsewhere.                                                              *)
(* ------------------------------------------------------------------------- *)

let spectrum_flat = new_definition
 `spectrum_flat (k:A ring) (sg:real)
     (g:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex)
     (y:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) =
        if y IN group_carrier(general_linear_group(adele_ring k))
        then cnj(g(group_inv (general_linear_group(adele_ring k)) y)) *
             Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow --sg)
        else Cx(&0)`;;
