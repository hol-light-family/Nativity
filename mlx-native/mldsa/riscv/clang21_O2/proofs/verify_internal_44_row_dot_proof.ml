(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_row_dot_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_ROW_DOT = prove
 (MLDSA_VERIFY_INTERNAL_44_ROW_DOT_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let dst = `word_add sp (word 0x420):int32`
  and mat = `word_add sp (word 0x820):int32`
  and vec = `word_add sp (word 0x4c20):int32` in
  X_CHOOSE_THEN `trace:int32->int32->int32->num->num->int32->(32 address_uarch_event)list` (LABEL_TAC "dot")
    MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_ROW_EAGER_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`ms:num`;`rb:num`]
     MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--8) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa44_polyvec_matrix_pointwise_montgomery_row_eager):int32` 9 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_add (word_add sp (word 2047)) (word 33):int32 = word_add sp (word 0x820)`]) THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s9:riscvstate` THEN
  FIRST_ASSUM(fun th ->
    let oldevents = `read events (s9:riscvstate)` in
    if not(is_eq(concl th) && fst(dest_eq(concl th))=oldevents) then failwith "events";
    REMOVE_THEN "dot" (MP_TAC o REWRITE_RULE[th] o SPECL
     [oldevents;dst;mat;vec;`row:num`;`matrix:num->int32`;`z:num->int32`;
      `pc:num`;`word(pc+0xb358):int32`;`mc:num`;`ms:num`;`rb:num`])) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;
    MESON[] `(?es. P es /\ es=a /\ Q es) <=> P a /\ Q a`] THEN
  RISCV_BIGSTEP_TAC exec "s10" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
