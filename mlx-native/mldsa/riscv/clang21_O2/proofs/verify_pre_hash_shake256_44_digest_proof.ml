(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_digest_spec.ml";;
needs "lib/riscv/image_lift.ml";;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_PROLOGUE = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_PROLOGUE_STMT,
  let exec = MLDSA_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_PROLOGUE_EXEC in
  let load1_length = RISCV_SEGMENT_LENGTH_RULE rv32im_mldsa_multilevel_O2_load1 in
  X_GEN_TAC `pc:num` THEN WORD_FORALL_OFFSET_TAC 448 THEN
  X_GEN_TAC `bottom:int32` THEN REPEAT GEN_TAC THEN
  let stack_slots = map (fun n -> BITBLAST_RULE (vsubst
    [mk_small_numeral n,`n:num`;mk_small_numeral(448-n),`offset:num`]
    `word_sub (word_add bottom (word 448)) (word n):int32 =
     word_add bottom (word offset)`)) [448;4;8;12;16;20;24] in
  REWRITE_TAC(WORD_ADD_0::stack_slots) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nonoverlapping (bottom:int32,448)
      (word(pc + load1),LENGTH rv32im_mldsa_multilevel_O2_load1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[load1_length] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
   `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;
                         `val(mf:int32)`;`val(mr:int32)`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
    ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];
    ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec [1] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BITBLAST_RULE
    `word_add (word_add bottom (word 448)) (word 4294966848):int32 =
     bottom`]) THEN
  RV32_IMAGE_STEPS_TAC exec (2--18) THEN
  RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256):int32` 19 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s19:riscvstate` THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[APPEND; GSYM WORD_ADD; WORD_SUB; GSYM WORD_ADD_ASSOC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;
