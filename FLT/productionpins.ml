(* Pruned for this repository: none of the 3 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "Multivariate/measure.ml";;
needs "FLT/cuspspectral.ml";;
needs "FLT/cusprealization.ml";;
needs "FLT/cuspconstituent.ml";;

(* ------------------------------------------------------------------------- *)
(* The production pins (m,d,z,u,gen,n) as a function of d, u, gen and        *)
(* the box b: m is a Haar measure of adelic GL2 and n is the additive        *)
(* Haar measure of the adeles conditioned on b (restricted to b and          *)
(* scaled by the inverse measure of b); both Haar measures are CHOSEN by     *)
(* the HOL choice operator @; z is the set of units of the adeles.           *)
(* ------------------------------------------------------------------------- *)

let production_pins_of = new_definition
 `production_pins_of (k:A ring)
     (d:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
     (u:(A->bool)->((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
     (gen:(A->bool)->(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
     (b:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool) =
        ((@m:((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
               measure_space.
             haar_measure (general_linear_group(adele_ring k))
                (general_linear_topology (adele_ring k) (adele_topology k))
                m),
         d, {x | ring_unit (adele_ring k) x}, u, gen,
         measure_scale
          (inv(measure_value
                (@h. haar_measure (ring_additive_group(adele_ring k))
                       (adele_topology k) h) b))
          (restrict_measure
            (@h. haar_measure (ring_additive_group(adele_ring k))
                   (adele_topology k) h) b))`;;
