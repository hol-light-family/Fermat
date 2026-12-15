(* ========================================================================= *)
(* The integral structure of S_2(Gamma0(N)).                                 *)
(*                                                                           *)
(* GAMMA0_INTEGRAL_STRUCTURE_TWO: if the genus of X_0(N) given by the genus  *)
(* formula is at most the dimension of S_2(Gamma0(N))                        *)
(* (gamma0_genus_formula_le_dim_s2 N, mf_parlattice.ml), then S_2(Gamma0(N)) *)
(* has an integral structure. This is GAMMA0_INTEGRAL_STRUCTURE_GENUS_LB of  *)
(* mf_genusintegral.ml: the Hecke operators act on the periods by integer    *)
(* matrices, and the integer-valued parabolic homomorphisms span all of      *)
(* them.                                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "Library/isum.ml";;
needs "Library/ringtheory.ml";;
needs "FLT/mf_heckeintegral.ml";;
needs "FLT/mf_parlattice.ml";;
needs "FLT/mf_genusintegral.ml";;

let mf_intstructtwo_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The integral structure of S_2(Gamma0(N)) under the genus bound.           *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_INTEGRAL_STRUCTURE_TWO = prove
 (`!N. ~(N = 0) /\ gamma0_genus_formula_le_dim_s2 N
       ==> gamma0_integral_structure N 2`,
  MATCH_ACCEPT_TAC GAMMA0_INTEGRAL_STRUCTURE_GENUS_LB);;

the_interface := mf_intstructtwo_saved_interface;;
