(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_call_44_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_PACK_HINT_CALL = prove
 (MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_PACK_HINT_CALL_STMT,
  let exec=MLDSA_SIGNING_EXEC "sign_pack_hint_call_44" (0xa8a0,0xa8e8) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h->let th=MATCH_MP (SPEC_ALL MLDSA_NATIVE_PACK_SIG_C_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h in
    X_CHOOSE_THEN (mk_var("pack",type_of(fst(dest_exists(concl th))))) (LABEL_TAC "pack") th) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`ms:num`;`rb:num`] [] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
  RV32_IMAGE_STEPS_TAC exec (1--5) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa44_pack_sig_c):int32` 6 THEN
  MLDSA_SIGNING_CALL_TAC exec "pack" [`read events s`;`sig:int32`;`word_add sp (word 0xac20):int32`;
                                      `c:num`;`pc:num`;`sp:int32`;`read RA s`] 7 THEN
  RV32_IMAGE_STEPS_TAC exec (8--18) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa44_pack_sig_h):int32` 19 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_NORM_REJECT_TO_CLEAR  =
  mldsa_sign44_before_clear true;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_PACK_RETURN_TO_CLEAR  =
  mldsa_sign44_before_clear false;;
