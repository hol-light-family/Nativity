(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_image_65_87_spec.ml";;

let MLDSA_VERIFY_CHALLENGE_CALL_TAC name entry callee dst src sampler =
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+32) in
  let pc_at offset =
    vsubst [mk_small_numeral offset,`offset:num`] `word(pc+offset):int32` in
  let return_pc = pc_at (entry+32) and callee_pc = pc_at callee in
  let jump_events =
    vsubst [pc_at (entry+28),`from_pc:int32`;callee_pc,`to_pc:int32`]
      `CONS (EventJump((from_pc:int32),(to_pc:int32),T)) e` in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "sampler" o MATCH_MP
   (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
     sampler)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REMOVE_THEN "sampler" (MP_TAC o SPECL
   [dst;src;`challenge:num`;`pc:num`;`sp:int32`;return_pc;`mc:int32`;`rb:int32`]) THEN
  REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    DISCH_THEN(X_CHOOSE_THEN `call:(32 address_uarch_event)list` (LABEL_TAC "sampler"))] THEN
  META_EXISTS_TAC THEN GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`]
     MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--7) THEN RV32_JALR_STEP_TAC exec callee_pc 8 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s8:riscvstate` THEN
  REMOVE_THEN "sampler" (MP_TAC o SPEC jump_events) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  RISCV_BIGSTEP_TAC exec "s9" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC];;

let MLDSA_VERIFY_INTERNAL_65_CHALLENGE_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp challenge (mc:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
    ALLPAIRS nonoverlapping [word_sub sp (word 752),752;word_add sp (word 0x8020),1024]
                             [word pc,libmldsa_size;ea,el] /\
    mld_poly_challenge_terminates 49 48 challenge
    ==> ?delta. !e.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
            (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
          read PC s = word(pc+0xf6d8) /\ read SP s = sp /\
          read(memory :> bytes(word_add sp (word 0x9860),48)) s = challenge /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0xf6f8) /\ read SP s = sp /\
          (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x8020)) (word(4*i)))) s =
                        mld_poly_challenge 49 48 challenge i) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [word_add sp (word 0x8020),1024;word_add sp (word 0x9860),48;word_sub sp (word 752),752;
             word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
            [word_add sp (word 0x8020),1024;word_sub sp (word 752),752])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 0x8020),1024);memory :> bytes(word_sub sp (word 752),752)])`;;

let MLDSA_VERIFY_INTERNAL_65_CHALLENGE = assume_spec MLDSA_VERIFY_INTERNAL_65_CHALLENGE_STMT;;

let MLDSA_VERIFY_INTERNAL_87_CHALLENGE_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp challenge (mc:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
    ALLPAIRS nonoverlapping [word_sub sp (word 752),752;word_add sp (word 0xe820),1024]
                             [word pc,libmldsa_size;ea,el] /\
    mld_poly_challenge_terminates 60 64 challenge
    ==> ?delta. !e.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
            (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
          read PC s = word(pc+0x13fe4) /\ read SP s = sp /\
          read(memory :> bytes(word_add sp (word 0x10860),64)) s = challenge /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0x14004) /\ read SP s = sp /\
          (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0xe820)) (word(4*i)))) s =
                        mld_poly_challenge 60 64 challenge i) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [word_add sp (word 0xe820),1024;word_add sp (word 0x10860),64;word_sub sp (word 752),752;
             word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
            [word_add sp (word 0xe820),1024;word_sub sp (word 752),752])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 0xe820),1024);memory :> bytes(word_sub sp (word 752),752)])`;;

let MLDSA_VERIFY_INTERNAL_87_CHALLENGE = assume_spec MLDSA_VERIFY_INTERNAL_87_CHALLENGE_STMT;;
