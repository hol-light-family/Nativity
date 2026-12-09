(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "mlkem/riscv/lib/montgomery.ml";;
needs "mlkem/riscv/lib/poly_loop.ml";;
needs "riscv/proofs/consttime.ml";;
needs "lib/riscv/event_bounds.ml";;

let RV32_TOMONT_LOOP_PRODUCT =
  let th = SPECL [`y:int32`; `word 1353:int32`] RV32_MONT_PRODUCT in
  REWRITE_RULE[WORD_REDUCE_CONV `word_mul (word 1353) (word 0xf3010000):int32`;
    WORD_RULE `word_mul (word 0x50490000) y:int32 = word_mul y (word 0x50490000)`] th;;

let RV32_TOMONT_ROW_TAC exec entry finish ptr limit factor events events_def =
  let phase label tac ((_,w) as g) =
    try tac g with Failure msg ->
      let residual=string_of_term w in
      failwith(label^": "^msg^": "^String.sub residual 0 (min 500 (String.length residual))) in
  let at=vsubst[ptr,`P:(riscvstate,int32)component`;
    limit,`E:(riscvstate,int32)component`;factor,`factor_reg:(riscvstate,int32)component`;
    events,`trace:int32->num->num->(32 address_uarch_event)list`] in
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS; NONOVERLAPPING_CLAUSES] THEN
  STRIP_TAC THEN
  phase "tomont loop invariant" (ENSURES_WHILE_UP2_TAC `256` entry finish
   (at `\i s. read P s = word_add a (word(2 * i)) /\
          read E s = word_add a (word 512) /\ read factor_reg s = (word 4294963967:int32) /\
          read A2 s = word 1353 /\ read A3 s = word 0x50490000 /\
          (!j. j < i ==> read (memory :> bytes16 (word_add a (word(2*j)))) s = montred_scalar (word_mul (word_sx (x j)) (word 1353))) /\
          (!j. i <= j /\ j < 256 ==> read (memory :> bytes16
                 (word_add a (word(2 * j)))) s = x j) /\
          read events s =
            APPEND (ENUMERATEL i ((trace:int32->num->num->(32 address_uarch_event)list) a pc)) e`)) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    phase "tomont loop entry" (MATCH_MP_TAC ENSURES_ALREADY) THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MULT_CLAUSES; WORD_ADD_0; ENUMERATEL; APPEND; LT; LE_0] THEN
    TRY (ASM_ARITH_TAC THEN NO_TAC) THEN phase "tomont identity frame" SUBSUMED_ID_MAYCHANGE_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN phase "tomont iteration init" (ENSURES_INIT_TAC "s0") THEN
    SUBGOAL_THEN `aligned 2 (word_add a (word(2 * i)):int32)` ASSUME_TAC THENL
     [phase "tomont pointer alignment" (MATCH_MP_TAC ALIGNED_WORD_ADD) THEN
      ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes16 (word_add a (word(2 * i)))) s0 = x i /\
      (!j. i + 1 <= j /\ j < 256 ==>
           read (memory :> bytes16 (word_add a (word(2 * j)))) s0 = x j)`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; GEN_TAC THEN STRIP_TAC] THEN
      phase "tomont preserved reads" (FIRST_X_ASSUM MATCH_MP_TAC) THEN ASM_ARITH_TAC; ALL_TAC] THEN
    phase "tomont iteration" (RV32_IMAGE_STEPS_TAC exec (1--10)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RV32_POLY_ADVANCE_256] THEN
    CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN
      REWRITE_TAC[ARITH_RULE `j < i + 1 <=> j < i \/ j = i`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[RV32_TOMONT_LOOP_PRODUCT];
      REWRITE_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC;
                  events_def; APPEND] THEN
      COND_CASES_TAC THEN REWRITE_TAC[]];
    phase "tomont loop exit" (ENSURES_INIT_TAC "s0") THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]];;

let RV32_TOMONT_LANE = prove
 (`!x:int16. (ival(montred_scalar(word_mul (word_sx x) (word 1353))) ==
             (&2 pow 16 * ival x) rem &3329) (mod &3329) /\
             abs(ival(montred_scalar(word_mul (word_sx x) (word 1353)))) <= &3328`,
  GEN_TAC THEN REWRITE_TAC[MONTRED_NEON_SCALAR; INT_CONG_RREM] THEN
  MP_TAC(MLKEM_NATIVE_CONGBOUND_RULE undefined
   `montred_scalar(word_mul (word_sx (x:int16)) (word 1353))`) THEN
  MATCH_MP_TAC(TAUT `(p ==> p') /\ (q ==> q') ==> p /\ q ==> p' /\ q'`) THEN
  CONJ_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(a * b:int == c) (mod n)
    ==> (x == a * y * b) (mod n) ==> (x == c * y) (mod n)`) THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV);;
