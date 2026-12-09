(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

let mldsa_pk_from_sk_result no call yes pklen =
  let n=mk_small_numeral and exec=MLDSA_SIGNING_EXEC ("pk_from_sk_result_"^string_of_int no) (no,yes+4) in
  let at=vsubst[n no,`no:num`;n yes,`yes:num`;n(yes+4),`stop:num`;n pklen,`pklen:num`] in
  let j=(call-no)/4+1 in
  prove(at `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc pk ok. aligned 4 (word pc:int32) /\ aligned 4 mf /\
    ALL(nonoverlapping(pk,pklen)) [word pc,libmldsa_size;ea,el] ==>
    ?delta. !e B sp. aligned 16 sp ==>
    ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s=word(if ok then pc+yes else pc+no) /\ read SP s=sp /\ read S1 s=pk /\
          read(memory :> bytes32(word(pc + got_memset))) s=mf /\ read(memory :> bytes(ea,el)) s=ev /\
          read(memory :> bytes(pk,pklen)) s=B /\ read events s=e)
     (\s. read PC s=word(pc+stop) /\ read S1 s=(if ok then word 0 else word 0xfffffff9) /\
          read(memory :> bytes(pk,pklen)) s=(if ok then B else 0) /\ read events s=APPEND delta e /\
          memaccess_inbounds delta [pk,pklen;word(pc + got_memset),4;ea,el] [pk,pklen])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1] ,, MAYCHANGE [memory :> bytes(pk,pklen)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th->let rule=MATCH_MP(SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) th in
      X_CHOOSE_THEN(fst(dest_exists(concl rule))) (LABEL_TAC "fill") rule) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    BOOL_CASES_TAC `ok:bool` THEN REWRITE_TAC[] THENL
     [EXISTS_TAC `[]:(32 address_uarch_event)list` THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND;memaccess_inbounds_def;ALL];
      META_EXISTS_TAC THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      RV32_IMAGE_STEPS_TAC exec (1--(j-1)) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` j THEN
      MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;`pc:num`;`pk:int32`;`word 0:int32`;at `word pklen:int32`;`read RA s`] (j+1) THEN
      SUBGOAL_THEN(vsubst[mk_var("s"^string_of_int(j+1),`:riscvstate`),`s:riscvstate`](at `read(memory :> bytes(pk,pklen)) s=0`))
        ASSUME_TAC THENL [MATCH_MP_TAC MLDSA_SIGNING_ZERO_BYTES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec ((j+2)--(j+3)) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]]);;
