(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/invntt_layout.ml";;
needs "mlkem/riscv/lib/poly_loop.ml";;
needs "riscv/proofs/consttime.ml";;

let rv32_invntt_scale_events = new_definition
 `rv32_invntt_scale_events (a:int32) pc i =
    [EventJump(word(pc+mlkem_poly_invntt_tomont_scale_branch),word(if i + 1 < 256 then pc+mlkem_poly_invntt_tomont_scale else pc+mlkem_poly_invntt_tomont_scale_done),
               (i + 1 < 256));
     EventStore(word_add a (word(2 * i)),2);
     EventLoad(word_add a (word(2 * i)),2)]`;;

let RV32_INVNTT_SCALE_INBOUNDS = prove
 (`!n a pc. n <= 256 ==>
      memaccess_inbounds (ENUMERATEL n (rv32_invntt_scale_events a pc))
                         [a,512] [a,512]`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ENUMERATEL; memaccess_inbounds_def; ALL];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ENUMERATEL; MEMACCESS_INBOUNDS_APPEND] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[rv32_invntt_scale_events] THEN
      DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

let RV32_INVNTT_SCALE_PRODUCT =
  let th = SPECL [`y:int32`; `word 1441:int32`] RV32_MONT_PRODUCT in
  REWRITE_RULE[WORD_REDUCE_CONV `word_mul (word 1441) (word 0xf3010000):int32`;
    WORD_RULE `word_mul (word 0xd8a10000) y:int32 = word_mul y (word 0xd8a10000)`] th;;

let rv32_invntt_scale_stmt segment =
 (vsubst [segment,`segment:byte list`] `!e a x pc. aligned 2 a /\ nonoverlapping (a,512) (word(pc+load1),load1_size)
    ==> ensures riscv
         (\s. aligned_bytes_loaded s (word(pc+load1)) (segment:byte list) /\
              read PC s = word(pc+mlkem_poly_invntt_tomont_scale) /\ read A5 s = a /\
              read A2 s = word_add a (word 512) /\ read A1 s = word 4294963967 /\
              read A3 s = word 1441 /\ read A4 s = word 0xd8a10000 /\
              (!j. j < 256 ==> read (memory :> bytes16(word_add a (word(2*j)))) s = x j) /\
              read events s = e)
         (\s. read PC s = word(pc+mlkem_poly_invntt_tomont_scale_done) /\
              (!j. j < 256 ==> read (memory :> bytes16(word_add a (word(2*j)))) s = invntt_scale_c x j) /\
              read events s = APPEND (ENUMERATEL 256 (rv32_invntt_scale_events a pc)) e)
         (MAYCHANGE [PC; A5; A6; A7] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,512)])`);;

let RV32_INVNTT_SCALE_RULE exec stmt = prove
 (stmt,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS; NONOVERLAPPING_CLAUSES] THEN
  STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `256` `pc+mlkem_poly_invntt_tomont_scale` `pc+mlkem_poly_invntt_tomont_scale_done`
   `\i s. read A5 s = word_add a (word(2 * i)) /\
          read A2 s = word_add a (word 512) /\ read A1 s = word 4294963967 /\
          read A3 s = word 1441 /\ read A4 s = word 0xd8a10000 /\
          (!j. j < i ==> read (memory :> bytes16 (word_add a (word(2*j)))) s = invntt_scale_c x j) /\
          (!j. i <= j /\ j < 256 ==> read (memory :> bytes16
                 (word_add a (word(2 * j)))) s = x j) /\
          read events s =
            APPEND (ENUMERATEL i (rv32_invntt_scale_events a pc)) e` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MULT_CLAUSES; WORD_ADD_0; ENUMERATEL; APPEND; LT; LE_0] THEN
    TRY (ASM_ARITH_TAC THEN NO_TAC) THEN SUBSUMED_ID_MAYCHANGE_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned 2 (word_add a (word(2 * i)):int32)` ASSUME_TAC THENL
     [MATCH_MP_TAC ALIGNED_WORD_ADD THEN
      ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes16 (word_add a (word(2 * i)))) s0 = x i /\
      (!j. i + 1 <= j /\ j < 256 ==>
           read (memory :> bytes16 (word_add a (word(2 * j)))) s0 = x j)`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; GEN_TAC THEN STRIP_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--10) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RV32_POLY_ADVANCE_256] THEN
    CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN
      REWRITE_TAC[ARITH_RULE `j < i + 1 <=> j < i \/ j = i`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[RV32_INVNTT_SCALE_PRODUCT; invntt_scale_c; MONTRED_NEON_SCALAR];
      REWRITE_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC;
                  rv32_invntt_scale_events; APPEND] THEN
      COND_CASES_TAC THEN REWRITE_TAC[]];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
