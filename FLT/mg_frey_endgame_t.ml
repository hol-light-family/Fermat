(* Pruned for this repository: 4 of the 17 theorems of this file are kept.   *)

let mg_frey_endgame_t_saved_tie = !type_invention_error;;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "Library/binomial.ml";;
type_invention_error := false;;
needs "Library/iter.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/primitive.ml";;

let mg_frey_endgame_t_saved_interface = !the_interface;;
prioritize_real();;
prioritize_num();;
prioritize_int();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. TRIPLES OF INTEGERS OF SUM 0 WITH TWO COPRIME MEMBERS.                 *)
(* ========================================================================= *)

let INT_ZEROSUM_HALF_SQUARES_COPRIME = prove
 (`!(Y1:int) Y2 Y3 s.
        Y1 + Y2 + Y3 = &0 /\ coprime(Y1,Y2) /\
        &2 * s = Y1 pow 2 + Y2 pow 2 + Y3 pow 2
        ==> coprime(s,Y1 * Y2 * Y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `s:int = Y1 pow 2 + Y1 * Y2 + Y2 pow 2 /\ Y3:int = --(Y1 + Y2)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`&2 * s:int = Y1 pow 2 + Y2 pow 2 + Y3 pow 2`;
      `Y1 + Y2 + Y3:int = &0`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  REWRITE_TAC[INT_COPRIME_RMUL] THEN REPEAT CONJ_TAC THEN
  UNDISCH_TAC `coprime(Y1:int,Y2)` THEN CONV_TAC INTEGER_RULE);;

(* ========================================================================= *)
(* 2. THE INDEX OF A PRIME IN PRODUCTS AND POWERS OF INTEGERS.               *)
(* ========================================================================= *)

let INT_INDEX_MUL = prove
 (`!l (x:int) y.
        prime l /\ ~(x = &0) /\ ~(y = &0)
        ==> index l (num_of_int(abs(x * y))) =
            index l (num_of_int(abs x)) + index l (num_of_int(abs y))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[INT_ABS_MUL; NUM_OF_INT_MUL; INT_ABS_POS] THEN
  MATCH_MP_TAC INDEX_MUL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_ABS_ZERO]);;

let INT_INDEX_POW = prove
 (`!l (x:int) k.
        prime l
        ==> index l (num_of_int(abs(x pow k))) =
            k * index l (num_of_int(abs x))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[INT_ABS_POW; NUM_OF_INT_POW; INT_ABS_POS] THEN
  ASM_SIMP_TAC[INDEX_EXP]);;

let INT_INDEX_EQ_0 = prove
 (`!l (x:int).
        prime l
        ==> (index l (num_of_int(abs x)) = 0 <=>
             x = &0 \/ ~(&l divides x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INDEX_EQ_0] THEN
  SUBGOAL_THEN `~(l = 1)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  REWRITE_TAC[num_divides; GSYM INT_OF_NUM_EQ] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_ABS_ZERO; INT_DIVIDES_RABS]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_frey_endgame_t_saved_interface;;
type_invention_error := mg_frey_endgame_t_saved_tie;;
