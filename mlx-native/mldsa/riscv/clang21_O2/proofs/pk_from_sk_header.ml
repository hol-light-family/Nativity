(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

(* Clang loads the 32-byte rho using byte instructions and assembles
   eight 32-bit words. The following call copies the stored hash tr. *)
let mldsa_pk_from_sk_header entry copy tr =
  let n=mk_small_numeral and exec=MLDSA_SIGNING_EXEC ("pk_from_sk_header_"^string_of_int entry) (entry,copy+4) in
  let addr k=vsubst[n k,`k:num`] `word_add sp (word k):int32` in
  let at=vsubst[n entry,`entry:num`;n(copy+4),`stop:num`;n tr,`tr:num`;n(tr+64),`rhooff:num`;n(tr+64-132),`anchor:num`] in
  let jump=(copy-entry)/4+1 and mkstate j=mk_var("s"^string_of_int j,`:riscvstate`) in

  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES] in
  prove(at `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
   !sp sk pc. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\
    ALL(nonoverlapping(word_add sp (word tr),96)) [word pc,libmldsa_size;sk,128;ea,el] ==>
    ?delta. !e rho hash mf mr. ensures riscv
    (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) mf mr) /\
         read PC s=word(pc+entry) /\ read SP s=sp /\ read A1 s=sk /\ read S2 s=sk /\
         read(memory :> bytes256 sk) s=rho /\ read(memory :> bytes(word_add sk (word 64),64)) s=hash /\
         read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
    (\s. read PC s=word(pc+stop) /\ read S6 s=word_add sp (word anchor) /\
         read(memory :> bytes256(word_add sp (word rhooff))) s=rho /\ read(memory :> bytes(word_add sp (word tr),64)) s=hash /\
         read events s=APPEND delta e /\ memaccess_inbounds delta [sk,128;word_add sp (word tr),96;word(pc + got_memcpy),4;ea,el]
                  [word_add sp (word tr),96])
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S4;S5;S6;S7] ,, MAYCHANGE [memory :> bytes(word_add sp (word tr),96)])`,
   REPEAT GEN_TAC THEN DISCH_THEN(fun ext->let th=MATCH_MP(SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) ext in
     X_CHOOSE_THEN(fst(dest_exists(concl th))) (LABEL_TAC "copy") th) THEN
   REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
   META_EXISTS_TAC THEN REPEAT GEN_TAC THEN MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`mf:num`;`mr:num`] [] THEN
   FIRST_ASSUM(MAP_EVERY ASSUME_TAC o CONJUNCTS o CONV_RULE(READ_MEMORY_SPLIT_CONV 5) o
     check(fun th->concl th=`read(memory :> bytes256 sk) s0=rho`)) THEN
   RV32_IMAGE_STEPS_TAC exec (1--(jump-1)) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` jump THEN
   SUBGOAL_THEN (vsubst[mkstate jump,`s:riscvstate`;addr(tr+64),`p:int32`] `read(memory :> bytes256 p) s=rho`) ASSUME_TAC THENL
    [CONV_TAC(READ_MEMORY_SPLIT_CONV 3) THEN REWRITE_TAC ar THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     ASM_REWRITE_TAC[] THEN POP_ASSUM_LIST(K ALL_TAC) THEN BITBLAST_TAC;ALL_TAC] THEN
   RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (mkstate jump) THEN
   FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
   MLDSA_SIGNING_CALL_TAC exec "copy" [`read events s`;`pc:num`;addr tr;`word_add sk (word 64):int32`;`word 64:int32`;`hash:num`;`read RA s`] (jump+1) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
