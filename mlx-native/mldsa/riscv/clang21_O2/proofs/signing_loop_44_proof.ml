(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_44_spec.ml";;

let MLDSA_SIGN44_DECISION = prove
 (MLDSA_SIGN44_DECISION_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM(K ALL_TAC) THEN
  REWRITE_TAC[rv32_mldsa44_loop_test;rv32_mldsa44_loop_head;rv32_mldsa44_loop_exit;
              rv32_mldsa44_decision_events;rv32_mldsa44_retry_frame;LET_DEF;LET_END_DEF] THEN
  ASM_CASES_TAC `reject:bool` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `val(word n:int32) = n` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MLD_MAX_SIGNING_ATTEMPTS_CLAUSES]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_CASES_TAC `n < 16381` THEN
    REWRITE_TAC[MLD_MAX_SIGNING_ATTEMPTS_CLAUSES;ARITH_RULE `n+1 < 16382 <=> n < 16381`] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC MLDSA44_SIGN_RETRY_EXEC (1--5) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP (SPEC `n:num` MLDSA44_SIGN_INDEX_WORD)
      (ASSUME `n < mld_max_signing_attempts 4`)]) THEN
    RV32_IMAGE_STEPS_TAC MLDSA44_SIGN_RETRY_EXEC [6] THEN
    FIRST_ASSUM(fun th -> if concl th = `n < 16381` || concl th = `~(n < 16381)`
      then RULE_ASSUM_TAC(REWRITE_RULE[word_ult;ASSUME `val(word n:int32) = n`;
                 WORD_REDUCE_CONV `val(word 16381:int32)`;th]) else failwith "attempt bound") THENL
     [ALL_TAC;RV32_IMAGE_STEPS_TAC MLDSA44_SIGN_RETRY_EXEC [7;8]];
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC MLDSA44_SIGN_RETRY_EXEC (1--3)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND;WORD_ADD]);;

let MLDSA_SIGN44_CHAIN = prove
 (MLDSA_SIGN44_CHAIN_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i <= last ==> ensures riscv (start 0) (test i) C` MP_TAC THENL
   [INDUCT_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC `(start:num->riscvstate->bool) (SUC i)` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
    EXISTS_TAC `(test:num->riscvstate->bool) i` THEN
    ASM_SIMP_TAC[ARITH_RULE `SUC i <= last ==> i <= last /\ i < last`];
    DISCH_THEN(MP_TAC o SPEC `last:num`) THEN REWRITE_TAC[LE_REFL] THEN
    DISCH_TAC THEN MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
    EXISTS_TAC `(test:num->riscvstate->bool) last` THEN ASM_REWRITE_TAC[]]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_BOUNDED_LOOP = prove
 (MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_BOUNDED_LOOP_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MLDSA_SIGN44_CHAIN THEN
  MAP_EVERY EXISTS_TAC
    [`last:num`;
     `\i s. rv32_mldsa44_loop_test pc i (reject i) (APPEND (body i) (history i)) s /\ J (SUC i) s`] THEN
  BETA_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`pc:num`;`i:num`;`(reject:num->bool) i`;
       `APPEND (body (i:num)) (history i):(32 address_uarch_event)list`;`(J:num->riscvstate->bool) (SUC i)`]
      MLDSA_SIGN44_DECISION) THEN
    SUBGOAL_THEN `i < mld_max_signing_attempts 4 /\ i+1 < mld_max_signing_attempts 4`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[LET_DEF;LET_END_DEF;ADD1];
    MP_TAC(SPECL [`pc:num`;`last:num`;`(reject:num->bool) last`;
      `APPEND (body (last:num)) (history last):(32 address_uarch_event)list`;`(J:num->riscvstate->bool) (SUC last)`]
      MLDSA_SIGN44_DECISION) THEN
    SUBGOAL_THEN `~(reject last /\ last+1 < mld_max_signing_attempts 4)` ASSUME_TAC THENL
     [ASM_CASES_TAC `(reject:num->bool) last` THEN ASM_SIMP_TAC[GSYM ADD1;LT_REFL];ALL_TAC] THEN
    ASM_SIMP_TAC[LET_DEF;LET_END_DEF]] THEN
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC `rv32_mldsa44_retry_frame` THEN ASM_REWRITE_TAC[]);;
