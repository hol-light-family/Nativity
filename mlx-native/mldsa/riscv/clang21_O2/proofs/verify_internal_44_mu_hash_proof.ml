(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_mu_hash_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_HASH_MU = prove
 (MLDSA_VERIFY_INTERNAL_44_HASH_MU_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let dst = `word_add sp (word 0x5c60):int32` and traddr = `word_add sp (word 0x4820):int32` in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    LABEL_TAC "hash" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_H44_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
    witness "fill" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) h)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REMOVE_THEN "hash" (MP_TAC o SPECL [dst;traddr;`64`;`prefix:int32`;`n:num`;`message:int32`;`m:num`;
    `pc:num`;`cp:int32`;`rb:int32`;`sp:int32`;`word(pc+0xb2a8):int32`]) THEN
  ASM_REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;ARITH_RULE `64<2 EXP 32`] THEN
  ANTS_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; DISCH_THEN(witness "hash")] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];
    ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  RV32_IMAGE_STEPS_TAC exec (1--13) THEN RV32_JALR_STEP_TAC exec `word(pc + mld_H44):int32` 14 THEN
  MLDSA_SPONGE_CALL_TAC exec "hash" [`read events s`;`tr:byte list`;`p:byte list`;`msg:byte list`] 15 THEN
  RV32_IMAGE_STEPS_TAC exec (16--21) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 22 THEN
  MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;`pc:num`;traddr;`word 0:int32`;`word 64:int32`;`read RA s`] 23 THEN
  MP_TAC(SPECL [`s23:riscvstate`;traddr;`64`] MLDSA_SIGNING_ZERO_BYTES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
