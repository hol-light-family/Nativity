(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_decision_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_POST_SQUEEZE_RETURN = prove
 (MLDSA_VERIFY_INTERNAL_44_POST_SQUEEZE_RETURN_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let witness label th =
    X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let resume events th =
    FIRST_ASSUM(fun initial ->
      if is_eq(concl initial) && lhs(concl initial) = events
      then MP_TAC(REWRITE_RULE[initial] th) else failwith "incoming events") in
  let apply_block label args n =
    USE_THEN label (resume (hd args) o SPECL args) THEN
    REWRITE_TAC[C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI;ALL] THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int n) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    witness "release" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
    witness "fill" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) h) THEN
    LABEL_TAC "wipe" (MATCH_MP (SPEC_ALL MLDSA_VERIFY_INTERNAL_44_WIPE) h)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REMOVE_THEN "wipe" (MP_TAC o SPECL [`pc:num`;`sp:int32`]) THEN
  ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN DISCH_THEN(witness "clear") THEN
  MP_TAC(SPECL [`pc:num`;`base:int32`;`ra:int32`] MLDSA_VERIFY_INTERNAL_44_RETURN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(witness "return") THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--4) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256_release):int32` 5 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s5:riscvstate` THEN
  MLDSA_SIGNING_CALL_TAC exec "release"
    [`read events s`;`word_add sp (word 0x5fb0):int32`;`pc:num`;`mc:int32`;`mr:int32`;
     `sp:int32`;`word(pc+0xb4d4):int32`] 6 THEN
  mldsa_verify44_fill_tac 7 13 0x5fb0 208 THEN
  resume `read events s14` (SPECL [`read events s14`;`pc:num`;`sp:int32`;`word_add sp (word 0x5c40):int32`;
       `word_add sp (word 0x5c20):int32`;`x:num->byte`;`y:num->byte`] MLDSA_VERIFY_INTERNAL_44_CHALLENGE_COMPARE) THEN
  REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s15" THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s15:riscvstate` THEN
  apply_block "clear" [`read events s15`;`val(mc:int32)`;`val(mr:int32)`] 16 THEN
  apply_block "return" ([`read events s16`;`if !i. i<32 ==> (x:num->byte) i = y i then word 0:int32 else word 0xfffffffa`] @
     map (fun i -> mk_var("r" ^ string_of_int i,`:int32`)) (0--11)) 17 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
