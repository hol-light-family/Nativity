(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_extmu_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_EXTERNAL_MU = prove
 (MLDSA_VERIFY_INTERNAL_44_EXTERNAL_MU_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    let copy = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) h in
    X_CHOOSE_THEN (mk_var("copy",type_of(fst(dest_exists(concl copy))))) (LABEL_TAC "copy") copy) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
  RV32_IMAGE_STEPS_TAC exec (1--7) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 8 THEN
  MLDSA_SIGNING_CALL_TAC exec "copy" [`read events s`;`pc:num`;`word_add sp (word 0x5c60):int32`;
      `m:int32`;`word 64:int32`;`mu:num`;`read RA s`] 9 THEN
  RV32_IMAGE_STEPS_TAC exec [10] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
