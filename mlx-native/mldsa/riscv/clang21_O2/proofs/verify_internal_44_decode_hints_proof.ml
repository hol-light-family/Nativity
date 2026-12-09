(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_decode_hints_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_DECODE_HINTS = prove
 (MLDSA_VERIFY_INTERNAL_44_DECODE_HINTS_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "decode" o MATCH_MP
    (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
      MLDSA_NATIVE_SIG_UNPACK_HINTS_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REMOVE_THEN "decode" (MP_TAC o SPECL [`word_add sp (word 32):int32`;`sig:int32`;`pc:num`;
    `sp:int32`;`word(pc+0xb3e4):int32`;`row:num`;`b:num->byte`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PAIRWISE;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    DISCH_THEN(X_CHOOSE_THEN `hint_events:(32 address_uarch_event)list` (LABEL_TAC "decode"))] THEN
  ASM_CASES_TAC `mld_unpack_hints_ret 80 4 (b:num->byte) row = word 0` THEN
  (META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF] THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
       MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--4) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa44_sig_unpack_hints):int32` 5 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s5:riscvstate` THEN
  REMOVE_THEN "decode" (fun call -> FIRST_ASSUM(fun events ->
    if is_eq(concl events) && lhs(concl events) = `read events s5` then
      MP_TAC (REWRITE_RULE[events] (SPECL [`read events s5`;`mc:num`;`mr:num`] call))
    else failwith "incoming events")) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  RISCV_BIGSTEP_TAC exec "s6" THEN
  RV32_IMAGE_STEPS_TAC exec [7] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN
  REPEAT CONJ_TAC THEN
  TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
  TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) THEN
  ASM_SIMP_TAC[]));;
