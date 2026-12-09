(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_entry_spec.ml";;

let RV32_REJ_X4_ABSORB_ARGS = prove
 (RV32_REJ_X4_ABSORB_ARGS_STMT,
  W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 4 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `word_and sp (word 4294967264):int32 = sp` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 32 (sp:int32)` THEN REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN
    W(fun (_,w) -> ACCEPT_TAC(BITBLAST_RULE w)); ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC RV32_REJ_X4_EXEC (1--24) THEN
  RV32_JALR_STEP_TAC RV32_REJ_X4_EXEC `word(pc+mlkem_shake128x4_init):int32` 25 THEN
  RV32_JALR_STEP_TAC RV32_REJ_X4_INIT_EXEC `word(pc+0xaee4):int32` 26 THEN
  RV32_IMAGE_STEPS_TAC RV32_REJ_X4_EXEC (27--33) THEN
  RV32_JALR_STEP_TAC RV32_REJ_X4_EXEC `word(pc+mlkem_shake128x4_absorb_once):int32` 34 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (_,w) -> let _,b = dest_exists w in
    EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`]
                     (lhs(hd(conjuncts b))))) THEN
  REWRITE_TAC[APPEND] THEN CONJ_TAC THENL
   [UNIFY_REFL_TAC; DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;
