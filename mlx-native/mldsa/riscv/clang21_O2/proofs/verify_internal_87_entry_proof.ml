(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_87_entry_spec.ml";;

let MLDSA_VERIFY_INTERNAL_87_ENTRY_TO_MEMCPY = prove
 (MLDSA_VERIFY_INTERNAL_87_ENTRY_TO_MEMCPY_STMT,
  let exec = MLDSA_SIGNING_EXEC "verify_internal_87_entry"
    (layout "mldsa87_verify_internal",0x13e74) in
  let stack_choice = prove
   (`!w:int32. aligned 16 w ==>
       word_and w (word 4294967264) = w \/
       word_and w (word 4294967264) = word_sub w (word 16)`,
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(BITBLAST_RULE
     `word_and w (word 15):int32=word 0 ==>
      word_and w (word 4294967264)=w \/
      word_and w (word 4294967264)=word_sub w (word 16)`) THEN
    UNDISCH_TAC `aligned 16 (w:int32)` THEN REWRITE_TAC[aligned;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[DIVIDES_MOD] THEN
    MP_TAC(ISPECL [`w:int32`;`4`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[])
  and stack_slots = map (fun n -> BITBLAST_RULE (vsubst
      [mk_small_numeral n,`n:num`;mk_small_numeral(69120-n),`m:num`]
      `word_sub (word_add bottom (word 69120)) (word n):int32 = word_add bottom (word m)`))
    ([69120;69088;2032] @ map (fun i -> 4*i) (1--11)) in
  let stack_rules = WORD_ADD_0::stack_slots in
  X_GEN_TAC `pc:num` THEN WORD_FORALL_OFFSET_TAC 69120 THEN
  X_GEN_TAC `bottom:int32` THEN REPEAT GEN_TAC THEN
  REWRITE_TAC(ALL::NONOVERLAPPING_CLAUSES::stack_rules) THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (bottom:int32) /\
                aligned 16 (word_add bottom (word 32):int32)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `word_add bottom (word 32):int32` stack_choice) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add bottom (word 32)) (word 16):int32 =
                         word_add bottom (word 16)`] THEN
  DISCH_THEN DISJ_CASES_TAC THEN
  (META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;
              LET_DEF;LET_END_DEF;mldsa_verify87_local_sp] THEN
  REWRITE_TAC stack_rules THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
   `aligned_bytes_loaded s0 (word(pc + load1))
      rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
    ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC exec [1] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BITBLAST_RULE
    `word_add (word_add bottom (word 69120)) (word 4294965264):int32 =
      word_add bottom (word 67088)`]) THEN
  RV32_IMAGE_STEPS_TAC exec (2--30) THEN
  RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 31 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
  TRY(DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC)));;
