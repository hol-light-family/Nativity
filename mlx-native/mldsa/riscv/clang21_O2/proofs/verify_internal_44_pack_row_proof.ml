(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_pack_row_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_PACK_ROW = prove
 (MLDSA_VERIFY_INTERNAL_44_PACK_ROW_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let a = `word_add sp (word 0x420):int32` and h = `word_add sp (word 32):int32` in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC MLDSA_NATIVE_POLY_USE_HINT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  DISCH_THEN(X_CHOOSE_THEN
    `hint_trace:int32->int32->num->int32->(num->int32)->(num->int32)->(32 address_uarch_event)list`
    (LABEL_TAC "hint")) THEN
  MP_TAC MLDSA_NATIVE_POLYW1_PACK_88_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  DISCH_THEN(X_CHOOSE_THEN `pack_trace:int32->int32->num->int32->(32 address_uarch_event)list`
    (LABEL_TAC "pack")) THEN
  ASM_CASES_TAC `row+1=4` THEN
  (META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--3) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa44_poly_use_hint):int32` 4 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s4:riscvstate` THEN
  MLDSA_SIGNING_CALL_TAC ~simps:[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] exec "hint"
    [`read events s`;a;h;`x:num->int32`;`y:num->int32`;`pc:num`;`word(pc+0xb3f8):int32`;
      `mc:num`;`mf:num`;`mr:num`] 5 THEN
  RV32_IMAGE_STEPS_TAC exec (6--8) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_polyw1_pack_88):int32` 9 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s9:riscvstate` THEN
  MLDSA_SIGNING_CALL_TAC ~simps:[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] exec "pack"
    [`read events s`;`d:int32`;a;`mld_poly_use_hint_88 x y`;`pc:num`;`word(pc+0xb408):int32`;
      `mc:num`;`mf:num`;`mr:num`] 10 THEN
  RV32_IMAGE_STEPS_TAC exec (11--13) THEN ENSURES_FINAL_STATE_TAC THEN
  SUBGOAL_THEN `((word_add (word row) (word 1):int32) = word 4 <=> row+1=4)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD;GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `row<4 ==> row+1<4294967296`];ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD;APPEND;GSYM APPEND_ASSOC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  ((MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) ORELSE DISCHARGE_MEMACCESS_INBOUNDS_TAC)));;
