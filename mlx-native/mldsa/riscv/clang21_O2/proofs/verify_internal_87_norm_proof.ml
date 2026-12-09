(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_87_norm_spec.ml";;

let MLDSA_VERIFY_INTERNAL_87_NORM_GATE = prove
 (MLDSA_VERIFY_INTERNAL_87_NORM_GATE_STMT,
  X_CHOOSE_THEN `f:int32->num->int32->int32->(32 address_uarch_event)list`
    (LABEL_TAC "norm") MLDSA_NATIVE_POLYVECL_CHKNORM_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  EXISTS_TAC `\pc sp z bad.
    CONS (EventJump(word(pc+0x13eac), word(if bad then pc+0x14254 else pc+0x13eb0),bad))
      (APPEND ((f:int32->num->int32->int32->(32 address_uarch_event)list) z pc (word_sub sp (word 32)) (word(pc+0x13ea8)))
         [EventJump(word(pc+0x13ea4),word(pc + mldsa87_polyvecl_chknorm),T)])` THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; LET_DEF; LET_END_DEF;
    MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 4 (z:int32)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) && rhs(concl th) = `z:int32`)) THEN
    ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC MLDSA_VERIFY_INTERNAL_87_NORM_EXEC (1--6) THEN
  RV32_JALR_STEP_TAC MLDSA_VERIFY_INTERNAL_87_NORM_EXEC `word(pc + mldsa87_polyvecl_chknorm):int32` 7 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s7:riscvstate` THEN
  MLDSA_SIGNING_CALL_TAC MLDSA_VERIFY_INTERNAL_87_NORM_EXEC "norm"
    [`read events s`;`z:int32`;`word 524168:int32`;`x:num->int32`;`pc:num`;`mc:num`;
     `mf:num`;`mr:num`;`sp:int32`;`word(pc+0x13ea8):int32`] 8 THEN
  RV32_IMAGE_STEPS_TAC MLDSA_VERIFY_INTERNAL_87_NORM_EXEC [9;10] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND] THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC);;
