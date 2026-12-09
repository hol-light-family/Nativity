(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let mldsa_verify_prehash_exec entry size mc =
  RISCV_IMAGE_EXEC_RULE rv32im_mldsa_multilevel_O2_load1 0x4440 mc (entry,entry+size);;

let mldsa_verify_prehash_pc n =
  vsubst [mk_small_numeral n,`n:num`] `word(pc+n):int32`;;

let mldsa_verify_prehash_cleanup_tac exec =
  RV32_IMAGE_STEPS_TAC exec (30--34) THEN
  RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 35 THEN
  MLDSA_SIGNING_CALL_TAC exec "fill"
    [`read events s`;`pc:num`;`read A0 s`;`word 0:int32`;`word 332:int32`;`read RA s`] 36 THEN
  RV32_IMAGE_STEPS_TAC exec (37--45);;

(* Start where verify_internal returns. Preserve every possible 32-bit result
   across memset, wipe the local prefix and restore the wrapper's caller. *)
let mldsa_verify_prehash_return exec entry =
  let at offset = mldsa_verify_prehash_pc (entry + offset) in
  prove
 (vsubst [mk_small_numeral (entry+0x68),`resume:num`]
  `!mf ea el ev. memset_full_contract mf ea el ev ==>
   !pc sp buf ra. aligned 4096 (word pc:int32) /\ aligned 4 ra /\ aligned 4 mf /\
    aligned 16 sp /\ aligned 16 buf /\
    nonoverlapping (buf,332) (ea,el) /\
    nonoverlapping (buf,332) (word pc,libmldsa_size) /\
    nonoverlapping (buf,332) (word_add sp (word 332),20)
    ==> ?delta. !e result r0 r1 r2 r3 addr_memcpy addr_randombytes.
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs)
            (rv32im_mldsa_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
          read PC s = word(pc+resume) /\ read SP s = buf /\
          read S0 s = word_add sp (word 352) /\ C_RETURN s = result /\
          read (memory :> bytes32(word_add sp (word 348))) s = ra /\
          read (memory :> bytes32(word_add sp (word 344))) s = r0 /\
          read (memory :> bytes32(word_add sp (word 340))) s = r1 /\
          read (memory :> bytes32(word_add sp (word 336))) s = r2 /\
          read (memory :> bytes32(word_add sp (word 332))) s = r3 /\
          read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = ra /\ C_RETURN s = result /\ read SP s = word_add sp (word 352) /\
          read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\ read S3 s = r3 /\
          (!i. i < 332 ==> read (memory :> bytes8(word_add buf (word i))) s = word 0) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [buf,332; word_add sp (word 332),20;
                                    ea,el; word(pc + got_memset),4] [buf,332])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3] ,,
      MAYCHANGE [memory :> bytes(buf,332)])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let fill = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) th in
    X_CHOOSE_THEN `fill:num->int32->int32->int32->int32->(32 address_uarch_event)list`
      (LABEL_TAC "fill") fill) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  EXISTS_TAC (vsubst [at 0xa4,`exitpc:int32`; at 0x80,`jump:int32`; at 0x84,`next:int32`]
   `APPEND [EventJump(exitpc:int32,ra:int32,T);
      EventLoad(word_add sp (word 332),4); EventLoad(word_add sp (word 336),4);
      EventLoad(word_add sp (word 340),4); EventLoad(word_add sp (word 344),4);
      EventLoad(word_add sp (word 348),4)]
     (APPEND ((fill:num->int32->int32->int32->int32->(32 address_uarch_event)list)
                pc buf (word 0) (word 332) (next:int32))
      [EventJump(jump:int32,word(pc + plt_memset),T)])`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`addr_memcpy:num`;`val(mf:int32)`;
                         `addr_randombytes:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
    ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC exec [29] THEN mldsa_verify_prehash_cleanup_tac exec THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD; GSYM APPEND_ASSOC; APPEND] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC);;
