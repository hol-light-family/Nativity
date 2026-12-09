(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_core_65_87_spec.ml";;

let MLDSA_SIGNING_COMPOSE_DECISIONS = prove
 (MLDSA_SIGNING_COMPOSE_DECISIONS_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mldsa_decision_stages] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [ensures] THEN X_GEN_TAC `si:riscvstate` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `si:riscvstate`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num->riscvstate->bool`
    (X_CHOOSE_THEN `evs:num->(32 address_uarch_event)list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(\(s:riscvstate) (t:riscvstate). T) ,, (\s (t:riscvstate). T) = (\s t. T)` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;seq];ALL_TAC] THEN
  SUBGOAL_THEN `ensures riscv (\s. s = si) (\s. Q s /\ frame si s) (\s t. T)` MP_TAC THENL
   [MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
    EXISTS_TAC `\s:riscvstate. before 0 (evs 0:(32 address_uarch_event)list) s /\ J 0 s` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`last:num`;
       `\i s:riscvstate. before i (evs i:(32 address_uarch_event)list) s /\ J (i:num) s`;
       `\i s:riscvstate. after i (evs i:(32 address_uarch_event)list) s /\ J (i:num) s`;
       `\s:riscvstate. Q s /\ frame (si:riscvstate) s`;`\(s:riscvstate) (t:riscvstate). T`] MLDSA_SIGN44_CHAIN) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC `R:riscvstate->riscvstate->bool` THEN REWRITE_TAC[subsumed] THEN
    MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN ASM_SIMP_TAC[ETA_AX];
    REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `si:riscvstate`) THEN REWRITE_TAC[]]);;

let rv32_mldsa65_core_stages,MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR,
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CORE_FROM_STAGES  =
  mldsa_sign_larger_core "rv32_mldsa65_core_stages" 13106 18 0x108a0 mld_sign_declass_65
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ATTEMPT_DECISION rv32_mldsa65_core_full;;

let rv32_mldsa87_core_stages,MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR,
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CORE_FROM_STAGES  =
  mldsa_sign_larger_core "rv32_mldsa87_core_stages" 9361 24 0x1a1a0 mld_sign_declass_87
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ATTEMPT_DECISION rv32_mldsa87_core_full;;
