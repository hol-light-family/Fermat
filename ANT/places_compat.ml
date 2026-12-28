(* ========================================================================= *)
(* RATIONAL_FIELD_COMPLEX_EMBEDDINGS of ANT/places.ml as it was stated       *)
(* before commit c5a0d88 of HOL Light, with subfield_generated real_ring {}  *)
(* for rational_field: see Library/hol_light_compat.ml.                      *)
(* ========================================================================= *)

needs "Library/hol_light_compat.ml";;
needs "ANT/places.ml";;

let RATIONAL_FIELD_COMPLEX_EMBEDDINGS_OLD = prove
 (`complex_embeddings(subfield_generated real_ring {}) HAS_SIZE 1 /\
   !g x. g IN complex_embeddings(subfield_generated real_ring {}) /\
         x IN ring_carrier(subfield_generated real_ring {})
         ==> g x = Cx x`,
  REWRITE_TAC[GSYM RATIONAL_FIELD_EQ_PRIME_SUBFIELD;
              RATIONAL_FIELD_COMPLEX_EMBEDDINGS]);;
