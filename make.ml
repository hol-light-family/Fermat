(* ========================================================================= *)
(* Fermat's Last Theorem in HOL Light: load the whole proof.                 *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "make.ml";;                                                       *)
(*                                                                           *)
(* HOL Light looks for a file first in the current directory and then in the *)
(* HOL Light directory: FLT/..., Elliptic/..., Modular/..., Algebra/... and  *)
(* some files of Library/, ANT/, Multivariate/ and 100/ are found here, the  *)
(* other library files in HOL Light itself. Every file loads what it needs,  *)
(* so the top file brings the whole proof.                                   *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data: on the      *)
(* full load the peak of memory falls from 12 GB to about 7 GB for 4 per     *)
(* cent more time. It does not change what is proved.                        *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

loadt "FLT/fermat_last_theorem.ml";;
