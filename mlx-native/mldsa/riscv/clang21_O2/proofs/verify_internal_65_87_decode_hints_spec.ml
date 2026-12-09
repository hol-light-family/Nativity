(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_spec.ml";;

let mldsa_verify_internal_decode_hints name hint_at call_pc reject_pc decoder =
  let branch_pc = call_pc + 20 in
  let success_pc = branch_pc + 4 in
  let exec = MLDSA_SIGNING_EXEC name (call_pc,success_pc) in
  let n = mk_small_numeral in
  let at tm = hint_at (vsubst [n call_pc,`callpc:num`; n branch_pc,`branchpc:num`;
                               n success_pc,`successpc:num`; n reject_pc,`rejectpc:num`] tm) in
  prove
 (at `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp sig row b.
    aligned 4096 (word pc:int32) /\ aligned 16 sp /\ aligned 4 mf /\ row<rows /\
    ALLPAIRS nonoverlapping
      [word_add sp (word 32),1024;word_sub sp (word 32),32]
      [word pc,libmldsa_size;word_add sig (word hintbase),hintlen;ea,el]
    ==> ?delta. !e mc mr.
    ensures riscv
      (\s. ALL (\(a,d). bytes_loaded s a d) (rv32im_mldsa_multilevel_O2_image pc mc (val mf) mr) /\
           read PC s = word(pc+callpc) /\ read SP s = sp /\ read S3 s = sig /\ read S4 s = word row /\
           (!i. i<hintlen ==> read(memory :> bytes8(word_add sig (word(hintbase+i)))) s = b i) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. let rc = mld_unpack_hints_ret omega rows b row in
           read PC s = word(pc+(if rc=word 0 then successpc else rejectpc)) /\
           (rc=word 0 ==> !i. i<256 ==> read(memory :> bytes32(word_add sp (word(32+4*i)))) s =
                                           mld_unpack_hints omega b row i) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_add sp (word 32),1024;word_sub sp (word 32),32;word_add sig (word hintbase),hintlen;ea,el;
              word(pc + got_memset),4]
             [word_add sp (word 32),1024;word_sub sp (word 32),32])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 32),1024);memory :> bytes(word_sub sp (word 32),32)])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "decode" o MATCH_MP
    (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
      decoder)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REMOVE_THEN "decode" (MP_TAC o SPECL [`word_add sp (word 32):int32`;`sig:int32`;`pc:num`;
    `sp:int32`;at `word(pc+branchpc):int32`;`row:num`;`b:num->byte`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PAIRWISE;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    DISCH_THEN(X_CHOOSE_THEN `hint_events:(32 address_uarch_event)list` (LABEL_TAC "decode"))] THEN
  ASM_CASES_TAC (at `mld_unpack_hints_ret omega rows (b:num->byte) row = word 0`) THEN
  (META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF] THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
       MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--4) THEN RV32_JALR_STEP_TAC exec (at `word(pc+entry):int32`) 5 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s5:riscvstate` THEN
  REMOVE_THEN "decode" (fun call -> FIRST_ASSUM(fun events ->
    if is_eq(concl events) && lhs(concl events) = `read events s5` then
      MP_TAC (REWRITE_RULE[events] (SPECL [`read events s5`;`mc:num`;`mr:num`] call))
    else failwith "incoming events")) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  RISCV_BIGSTEP_TAC exec "s6" THEN
  RV32_IMAGE_STEPS_TAC exec [7] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN
  REPEAT CONJ_TAC THEN
  TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
  TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) THEN
  ASM_SIMP_TAC[]));;

let MLDSA_VERIFY_INTERNAL_65_DECODE_HINTS  = assuming_proofs (fun () ->
  mldsa_verify_internal_decode_hints "verify_internal_65_decode_hints"
    mldsa_hint_full_at_65 0xf7bc 0xf948
    MLDSA_NATIVE_SIG_UNPACK_HINTS_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_VERIFY_INTERNAL_87_DECODE_HINTS  = assuming_proofs (fun () ->
  mldsa_verify_internal_decode_hints "verify_internal_87_decode_hints"
    mldsa_hint_full_at_87 0x140c8 0x14254
    MLDSA_NATIVE_SIG_UNPACK_HINTS_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
