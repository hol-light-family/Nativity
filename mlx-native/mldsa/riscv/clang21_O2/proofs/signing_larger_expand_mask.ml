(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_retry_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

let mldsa_signing_larger_expand_mask name head out seed l index nonce_call gamma =
  let n=mk_small_numeral in
  let at=vsubst[n head,`head:num`;n(head+48),`nextpc:num`;n out,`out:num`;n seed,`seedoff:num`;n l,`lanes:num`;
    n(256*l),`count:num`;n(1024*l),`bytesize:num`;index,`idx:(riscvstate,int32)component`] in
  prove (at `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
   !sp pc. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
     ALLPAIRS nonoverlapping [word_sub sp (word 4480),4480;word_add sp (word out),bytesize] [word pc,libmldsa_size;ea,el]
   ==> ?delta. !e n seed rb. n<mld_max_signing_attempts lanes ==>
     ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
            read PC s = word(pc+head) /\ read SP s = sp /\ read idx s = (word n:int32) /\
            read(memory :> bytes(word_add sp (word seedoff),64)) s = seed /\ read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = word(pc+nextpc) /\
            (!i. i<count ==> read(memory :> bytes32(word_add (word_add sp (word out)) (word(4*i)))) s =
                            mld_sign_y mld_poly_uniform_gamma1_19 seed (lanes*n) i) /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [word_sub sp (word 4480),4480;word_add sp (word seedoff),64;word_add sp (word out),bytesize;
                word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
               [word_sub sp (word 4480),4480;word_add sp (word out),bytesize])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(word_sub sp (word 4480),4480);memory :> bytes(word_add sp (word out),bytesize)])`,
  let exec=MLDSA_SIGNING_EXEC name (head,head+48) in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "expand" o MATCH_MP (SPEC_ALL gamma)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REMOVE_THEN "expand" (MP_TAC o SPECL [at `word_add sp (word out):int32`;at `word_add sp (word seedoff):int32`;`pc:num`;
                                       `sp:int32`;at `word(pc+nextpc):int32`]) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    DISCH_THEN(X_CHOOSE_THEN `sample:(32 address_uarch_event)list` (LABEL_TAC "sample"))] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN (at `lanes*n<65536`) ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[mld_max_signing_attempts]) THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] [] THEN
  MP_TAC(SPECL [`n:num`;`pc:num`;`e:(32 address_uarch_event)list`;`sp:int32`]
   nonce_call) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[C_ARGUMENTS] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
  REMOVE_THEN "sample" (MP_TAC o SPECL [`read events s1`;`seed:num`;at `lanes*n`;`rb:int32`]) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s2" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
