(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_api.ml";;

let MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig muaddr key sg mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\
    mld_matrix_terminates 6 5 (num_of_bytelist(list_of_seq key 32)) /\
    mld_poly_challenge_terminates 49 48 (num_of_bytelist(list_of_seq sg 48)) /\
    ALL (nonoverlapping (word_sub incoming (word 0xb0c0),0xb0c0))
       [word pc,libmldsa_size;pk,1952;sig,3309;ea,el;muaddr,64]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa65_verify_extmu) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;muaddr;pk] s /\
           (!i. i<1952 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<3309 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(muaddr,64)) s = mu /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s = (if mldsa_verify65_ok sg key mu then word 0 else word 0xfffffffa) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub incoming (word 0xb0c0),0xb0c0;pk,1952;sig,3309;muaddr,64;
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub incoming (word 0xb0c0),0xb0c0])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0xb0c0),0xb0c0)])`;;

let MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig muaddr key sg mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\
    mld_matrix_terminates 8 7 (num_of_bytelist(list_of_seq key 32)) /\
    mld_poly_challenge_terminates 60 64 (num_of_bytelist(list_of_seq sg 64)) /\
    ALL (nonoverlapping (word_sub incoming (word 0x121c0),0x121c0))
       [word pc,libmldsa_size;pk,2592;sig,4627;ea,el;muaddr,64]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa87_verify_extmu) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;muaddr;pk] s /\
           (!i. i<2592 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<4627 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(muaddr,64)) s = mu /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s = (if mldsa_verify87_ok sg key mu then word 0 else word 0xfffffffa) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub incoming (word 0x121c0),0x121c0;pk,2592;sig,4627;muaddr,64;
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub incoming (word 0x121c0),0x121c0])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0x121c0),0x121c0)])`;;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

(* The seven-instruction tail call leaves SP, RA and memory intact. *)
let mldsa_verify_extmu_large_full stmt name entry callee verify_mu verify_internal =
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+28) in
  let target = vsubst [mk_small_numeral callee,`callee:num`]
    `word(pc+callee):int32` in
  let contracts = [`mc:int32`;`mf:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let call_args =
    [`pc:num`;`incoming:int32`;`ra:int32`;`pk:int32`;`sig:int32`;
     `muaddr:int32`;`word 0:int32`;`word 1:int32`;`key:num->byte`;
     `sg:num->byte`;`[]:byte list`;`REPLICATE 64 (word 0:byte)`;`mu:num`;`mr:int32`] in
  prove
   (stmt,
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    MP_TAC(SPECL call_args
      (MATCH_MP (SPECL contracts verify_internal)
        (ASSUME `memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev`))) THEN
    REWRITE_TAC[LENGTH;LENGTH_REPLICATE;ALL;NONOVERLAPPING_CLAUSES;verify_mu] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[NONOVERLAPPING_TRIVIAL;NONOVERLAPPING_MODULO_TRIVIAL] THEN
    ANTS_TAC THENL [MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `core:(32 address_uarch_event)list` (LABEL_TAC "core")) THEN
    META_EXISTS_TAC THEN GEN_TAC THEN
    REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL
        [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec (1--6) THEN RV32_JALR_STEP_TAC exec target 7 THEN
    SUBGOAL_THEN
      `ALL (\(a,b). bytes_loaded s7 a b)
         (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32)))`
      ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    REMOVE_THEN "core" (MP_TAC o SPEC `read events s7:(32 address_uarch_event)list`) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    RISCV_BIGSTEP_TAC exec "s8" THEN
    FIRST_ASSUM(ASSUME_TAC o MLDSA_SIGNING_TRIM_EMPTY_READS) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

