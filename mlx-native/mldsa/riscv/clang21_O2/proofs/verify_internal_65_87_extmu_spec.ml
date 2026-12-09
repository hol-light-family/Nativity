(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

(* Both levels take the same nine-instruction path around the PLT call
   when S8 is nonzero. The copy source is S4, independent of the lengths. *)
let MLDSA_VERIFY_EXTERNAL_MU_TAC name entry offset =
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+36) in
  let dst = vsubst [mk_small_numeral offset,`offset:num`]
                  `word_add sp (word offset):int32` in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    let copy = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) h in
    X_CHOOSE_THEN (mk_var("copy",type_of(fst(dest_exists(concl copy))))) (LABEL_TAC "copy") copy) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
  RV32_IMAGE_STEPS_TAC exec (1--7) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 8 THEN
  MLDSA_SIGNING_CALL_TAC exec "copy" [`read events s`;`pc:num`;dst;
      `m:int32`;`word 64:int32`;`mu:num`;`read RA s`] 9 THEN
  RV32_IMAGE_STEPS_TAC exec [10] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC];;

let MLDSA_VERIFY_INTERNAL_65_EXTERNAL_MU_STMT =
 `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
    !pc sp m. aligned 4096 (word pc:int32) /\ aligned 4 mc /\ aligned 16 sp /\
    ALL (nonoverlapping (word_add sp (word 0x98a0),64)) [(m,64);(ea,el);(word pc,libmldsa_size)]
    ==> ?delta. !e ext mu mf mr.
    ~(ext = word 0) ==>
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs)
             (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) mf mr) /\
          read PC s = word(pc+0xf5a4) /\ read SP s = sp /\ read S4 s = m /\ read S8 s = ext /\
          read(memory :> bytes(m,64)) s = mu /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0xf6b0) /\ read(memory :> bytes(word_add sp (word 0x98a0),64)) s = mu /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [m,64;word_add sp (word 0x98a0),64;ea,el;word(pc + got_memcpy),4]
                                   [word_add sp (word 0x98a0),64])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_add sp (word 0x98a0),64)])`;;

let MLDSA_VERIFY_INTERNAL_65_EXTERNAL_MU = assume_spec MLDSA_VERIFY_INTERNAL_65_EXTERNAL_MU_STMT;;

let MLDSA_VERIFY_INTERNAL_87_EXTERNAL_MU_STMT =
 `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
    !pc sp m. aligned 4096 (word pc:int32) /\ aligned 4 mc /\ aligned 16 sp /\
    ALL (nonoverlapping (word_add sp (word 0x108a0),64)) [(m,64);(ea,el);(word pc,libmldsa_size)]
    ==> ?delta. !e ext mu mf mr.
    ~(ext = word 0) ==>
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs)
             (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) mf mr) /\
          read PC s = word(pc+0x13eb0) /\ read SP s = sp /\ read S4 s = m /\ read S8 s = ext /\
          read(memory :> bytes(m,64)) s = mu /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0x13fbc) /\ read(memory :> bytes(word_add sp (word 0x108a0),64)) s = mu /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [m,64;word_add sp (word 0x108a0),64;ea,el;word(pc + got_memcpy),4]
                                   [word_add sp (word 0x108a0),64])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_add sp (word 0x108a0),64)])`;;

let MLDSA_VERIFY_INTERNAL_87_EXTERNAL_MU = assume_spec MLDSA_VERIFY_INTERNAL_87_EXTERNAL_MU_STMT;;
