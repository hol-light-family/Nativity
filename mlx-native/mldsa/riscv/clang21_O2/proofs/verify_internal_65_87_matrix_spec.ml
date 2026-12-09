(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_87_spec.ml";;

let MLDSA_VERIFY_EAGER_MATRIX_CALL_TAC name entry callee matrix_full =
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+20) in
  let pc_at offset =
    vsubst [mk_small_numeral offset,`offset:num`] `word(pc+offset):int32` in
  let return_pc = pc_at (entry+20) and callee_pc = pc_at callee in
  let jump_events =
    vsubst [pc_at (entry+16),`from_pc:int32`;callee_pc,`to_pc:int32`]
      `CONS (EventJump((from_pc:int32),(to_pc:int32),T)) e` in
  let mat = `word_add sp (word 0x820):int32` in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "matrix" o MATCH_MP
   (SPECL [`mc:int32`;`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
          matrix_full)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REMOVE_THEN "matrix" (MP_TAC o SPECL
   [mat;`pk:int32`;`rho:num`;`pc:num`;`sp:int32`;return_pc]) THEN
  REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    DISCH_THEN(X_CHOOSE_THEN `call:(32 address_uarch_event)list` (LABEL_TAC "matrix"))] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
     MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];
    ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--4) THEN RV32_JALR_STEP_TAC exec callee_pc 5 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s5:riscvstate` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
   `word_add (word_add sp (word 2047)) (word 33):int32 = word_add sp (word 0x820)`]) THEN
  REMOVE_THEN "matrix" (MP_TAC o SPECL
   [jump_events;`mr:int32`]) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  RISCV_BIGSTEP_TAC exec "s6" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC];;

let MLDSA_VERIFY_INTERNAL_65_MATRIX_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev
    ==> !pc sp pk rho.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\ mld_matrix_terminates 6 5 rho /\
    nonoverlapping (word_sub sp (word 5072),5072) (pk,32) /\
    ALLPAIRS nonoverlapping [word_sub sp (word 5072),5072;word_add sp (word 0x820),30720]
                             [word pc,libmldsa_size;ea,el]
    ==> ?delta. !e (mr:int32).
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
            (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val mr)) /\
          read PC s = word(pc+0xf6c4) /\ read SP s = sp /\ read S2 s = pk /\
          read(memory :> bytes(pk,32)) s = rho /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0xf6d8) /\
          (!i. i<7680 ==> read(memory :> bytes32(word_add (word_add sp (word 0x820)) (word(4*i)))) s =
                          mld_polyvec_matrix_expand 5 rho i) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [pk,32;word_sub sp (word 5072),5072;word(pc + rodata_mld_KeccakF_RoundConstants),192;
             word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
            [word_add sp (word 0x820),30720;word_sub sp (word 5072),5072])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE
       [memory :> bytes(word_add sp (word 0x820),30720);
        memory :> bytes(word_sub sp (word 5072),5072)])`;;

let MLDSA_VERIFY_INTERNAL_65_MATRIX = assume_spec MLDSA_VERIFY_INTERNAL_65_MATRIX_STMT;;

let MLDSA_VERIFY_INTERNAL_87_MATRIX_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev
    ==> !pc sp pk rho.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\ mld_matrix_terminates 8 7 rho /\
    nonoverlapping (word_sub sp (word 5072),5072) (pk,32) /\
    ALLPAIRS nonoverlapping [word_sub sp (word 5072),5072;word_add sp (word 0x820),57344]
                             [word pc,libmldsa_size;ea,el]
    ==> ?delta. !e (mr:int32).
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
            (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val mr)) /\
          read PC s = word(pc+0x13fd0) /\ read SP s = sp /\ read S2 s = pk /\
          read(memory :> bytes(pk,32)) s = rho /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0x13fe4) /\
          (!i. i<14336 ==> read(memory :> bytes32(word_add (word_add sp (word 0x820)) (word(4*i)))) s =
                          mld_polyvec_matrix_expand 7 rho i) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [pk,32;word_sub sp (word 5072),5072;word(pc + rodata_mld_KeccakF_RoundConstants),192;
             word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
            [word_add sp (word 0x820),57344;word_sub sp (word 5072),5072])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE
       [memory :> bytes(word_add sp (word 0x820),57344);
        memory :> bytes(word_sub sp (word 5072),5072)])`;;

let MLDSA_VERIFY_INTERNAL_87_MATRIX = assume_spec MLDSA_VERIFY_INTERNAL_87_MATRIX_STMT;;
