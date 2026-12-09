(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

let mldsa_pk_from_sk_copy_rho entry copy call target sh rhooff =
  let n=mk_small_numeral in
  let at=vsubst[n entry,`entry:num`;n target,`target:num`;n(call+4),`ret:num`;n sh,`sh:num`;n rhooff,`rhooff:num`] in
  let exec=MLDSA_SIGNING_EXEC ("pk_from_sk_copy_rho_"^string_of_int entry) (entry,call+4) in
  let pos=(copy-entry)/4+1 and finish=(call-entry)/4+2 in
  prove(at `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
    !sp pk pc. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\
      ALL(nonoverlapping(pk,32)) [word_add sp (word rhooff),32;word pc,libmldsa_size;ea,el] ==>
      ?delta. !e s2 rho mf rb. ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) mf rb) /\
            read PC s=word(pc+entry) /\ read SP s=sp /\ read S1 s=pk /\ read S5 s=s2 /\
            read(memory :> bytes(word_add sp (word rhooff),32)) s=rho /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
       (\s. read PC s=word(pc+target) /\ read RA s=word(pc+ret) /\ read S7 s=word_add sp (word 32) /\
            C_ARGUMENTS [word_add pk (word 32);word_add sp (word 32);word_add sp (word sh);s2;word_add sp (word rhooff)] s /\
            read(memory :> bytes(pk,32)) s=rho /\ read events s=APPEND delta e /\
            memaccess_inbounds delta [word_add sp (word rhooff),32;pk,32;word(pc + got_memcpy),4;ea,el] [pk,32])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S7] ,, MAYCHANGE [memory :> bytes(pk,32)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun ext->let th=MATCH_MP(SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) ext in
      X_CHOOSE_THEN(fst(dest_exists(concl th))) (LABEL_TAC "copy") th) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI;C_ARGUMENTS] THEN STRIP_TAC THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`mf:num`;`rb:num`] [] THEN
    RV32_IMAGE_STEPS_TAC exec (1--(pos-1)) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` pos THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (mk_var("s"^string_of_int pos,`:riscvstate`)) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
    MLDSA_SIGNING_CALL_TAC exec "copy" [`read events s`;`pc:num`;`read A0 s`;`read A1 s`;`word 32:int32`;`rho:num`;`read RA s`] (pos+1) THEN
    RV32_IMAGE_STEPS_TAC exec ((pos+2)--(finish-1)) THEN RV32_JALR_STEP_TAC exec (at `word(pc+target):int32`) finish THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
