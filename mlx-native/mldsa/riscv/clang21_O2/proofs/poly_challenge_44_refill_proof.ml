(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_refill_spec.ml";;

let MLDSA44_CHALLENGE_REFILL = prove
 (MLDSA44_CHALLENGE_REFILL_STMT,
  let exec = MLDSA44_CHALLENGE_EXEC in
  let addr = [WORD_RULE `word_add (word_add sp (word 16)) (word 200):int32 = word_add sp (word 216)`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`word_add sp (word 224):int32`;`word_add sp (word 16):int32`;
     `pc:num`;`sp:int32`;`word(pc+0x8a80):int32`] MLDSA_SHAKE256_SQUEEZE136) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    DISCH_THEN(X_CHOOSE_THEN `call:(32 address_uarch_event)list` (LABEL_TAC "squeeze"))] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE] THEN
  MLDSA_SPONGE_INIT_TAC [] THEN
  RV32_IMAGE_STEPS_TAC exec (1--5) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256_squeeze):int32` 6 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s6:riscvstate` THEN
  FIRST_ASSUM(fun th ->
    let lhs = `read events (s6:riscvstate)` in
    if not(is_eq(concl th) && fst(dest_eq(concl th)) = lhs) then failwith "events";
    REMOVE_THEN "squeeze" (MP_TAC o REWRITE_RULE (th::addr) o SPECL
      [lhs;`state:1600 word`;`cp:num`;`ms:num`;`rb:num`])) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE] THEN
  RISCV_BIGSTEP_TAC exec "s7" THEN RV32_IMAGE_STEPS_TAC exec (8--9) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
