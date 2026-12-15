(* Pruned for this repository: none of the 7 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/haarmeasure.ml";;
needs "Multivariate/complexes.ml";;
needs "FLT/cfunspectral.ml";;
needs "FLT/cfunspecop.ml";;

(* ------------------------------------------------------------------------- *)
(* Completeness.                                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Completeness of an inner-product space of functions: every Cauchy         *)
(* sequence of s for ips_norm converges in s.                                *)
(* ------------------------------------------------------------------------- *)

let ips_complete = new_definition
 `ips_complete (s:(A->complex)->bool)
    (ip:(A->complex)->(A->complex)->complex) <=>
   !x:num->A->complex.
     (!n. x n IN s) /\
     (!e. &0 < e
          ==> ?N. !m n. N <= m /\ N <= n
                        ==> ips_norm ip (\a. x m a - x n a) < e)
     ==> ?l. l IN s /\
             !e. &0 < e
                 ==> ?N. !n. N <= n ==> ips_norm ip (\a. x n a - l a) < e`;;
