(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_wipe_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_WIPE = prove
 (MLDSA_VERIFY_INTERNAL_44_WIPE_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let fill = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) th in
    X_CHOOSE_THEN `fill:num->int32->int32->int32->int32->(32 address_uarch_event)list`
      (LABEL_TAC "fill") fill) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  mldsa_verify44_fill_tac 1 6 32 1024 THEN
  mldsa_verify44_fill_tac 8 13 1056 1024 THEN
  mldsa_verify44_fill_tac 15 22 2080 16384 THEN
  mldsa_verify44_fill_tac 24 33 0x4820 1024 THEN
  mldsa_verify44_fill_tac 35 44 0x4c20 4096 THEN
  mldsa_verify44_fill_tac 46 77 0x5c60 64 THEN
  mldsa_verify44_fill_tac 79 88 0x5ca0 768 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
   [CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    MLDSA_SIGNING_TRACE_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
