(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_finish_hints_44_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_FINISH_HINTS = prove
 (MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_FINISH_HINTS_STMT,
  let exec=MLDSA_SIGNING_EXEC "sign_hint_finish_44" (0xa8a0,0xa8a4) in
  let choose label=X_CHOOSE_THEN (mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label) in
  let layout=ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  let call label k args=let s=mk_var("s"^string_of_int(k-1),`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS s THEN
    REMOVE_THEN label (MP_TAC o SPECL(vsubst[s,`s:riscvstate`] `read events s`::args)) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int k) in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "copy") (LABEL_TAC "fill")) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  USE_THEN "copy" (fun h->MP_TAC(SPECL [`sig:int32`;`sp:int32`;`pc:num`]
     (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_PACK_HINT_CALL) h))) THEN
  ANTS_TAC THENL [layout;DISCH_THEN(choose "start")] THEN
  USE_THEN "fill" (fun h->MP_TAC(SPECL [`sig:int32`;`word_add sp (word 0x7920):int32`;`word_add sp (word 0x8920):int32`;
     `word_add sp (word 0x8c20):int32`;`x:num->int32`;`B:num->byte`;`pc:num`;`sp:int32`;`word(pc+0xa8e8):int32`]
    (MATCH_MP (SPEC_ALL MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h))) THEN
  ANTS_TAC THENL [layout;DISCH_THEN(choose "hints")] THEN
  choose "reset" (SPECL [`pc:num`;`sp:int32`] MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_PACK_RETURN_TO_CLEAR) THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`val(mf:int32)`;`rb:num`] [] THEN
  call "start" 1 [`c:num`;`val(mf:int32)`;`rb:num`] THEN
  call "hints" 2 [`val(mc:int32)`;`rb:num`] THEN
  call "reset" 3 [`mld_pack_hints_ret 80 4 (mld_polyvec_make_hint_88 x B)`] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
