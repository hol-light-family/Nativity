(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_add_loop_spec.ml";;

let RV32_POLY_ADD_LOOP = prove
 (RV32_POLY_ADD_LOOP_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `256` `pc+0x9fd4` `pc+0x9ff0`
   `\i s. read A0 s = word_add r (word(2*i)) /\ read A1 s = word_add b (word(2*i)) /\
          read A2 s = word_add b (word 512) /\
          (!j. j < i ==> read(memory :> bytes16(word_add r (word(2*j)))) s = word_add (x j) (y j)) /\
          (!j. i <= j /\ j < 256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s = x j) /\
          (!j. j < 256 ==> read(memory :> bytes16(word_add b (word(2*j)))) s = y j) /\
          read events s = APPEND (ENUMERATEL i (rv32_poly_add_events r b pc)) e` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MULT_CLAUSES; WORD_ADD_0; ENUMERATEL; APPEND; LT; LE_0] THEN
    TRY (ASM_ARITH_TAC THEN NO_TAC) THEN SUBSUMED_ID_MAYCHANGE_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun p ->
      SUBGOAL_THEN (vsubst[p,`p:int32`] `aligned 2 (word_add p (word(2*i)):int32)`) ASSUME_TAC THENL
       [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC]) [`r:int32`;`b:int32`] THEN
    SUBGOAL_THEN
     `read(memory :> bytes16(word_add r (word(2*i)))) s0 = x i /\
      read(memory :> bytes16(word_add b (word(2*i)))) s0 = y i /\
      (!j. i+1 <= j /\ j < 256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s0 = x j)`
      STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC RV32_POLY_ADD_EXEC (1--7) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[RV32_POLY_ADVANCE_256] THEN REPEAT CONJ_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[];
      CONV_TAC WORD_RULE; CONV_TAC WORD_RULE;
      X_GEN_TAC `j:num` THEN REWRITE_TAC[ARITH_RULE `j < i+1 <=> j < i \/ j=i`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[BITBLAST_RULE
        `!(x:int16) y. word_zx (word_add (word_sx y) (word_sx x):int32):int16 = word_add x y`];
      REWRITE_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC; rv32_poly_add_events; APPEND] THEN
      COND_CASES_TAC THEN REWRITE_TAC[]];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
