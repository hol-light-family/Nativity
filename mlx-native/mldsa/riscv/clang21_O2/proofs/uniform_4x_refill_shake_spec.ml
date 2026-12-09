(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_squeezeblocks_x4_spec.ml";;

let MLDSA_UNIFORM_4X_REFILL_SHAKE  = assuming_proofs (fun () ->
  let exec=MLDSA_SIGNING_EXEC "mldsa_poly_uniform_4x_refill_squeeze" (0x7658,0x7680) in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES] in
  let stack=WORD_RULE `word_sub (word_add base (word 336)) (word 336):int32 = base` in
  let flat=DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let normalize th=CONV_RULE (DEPTH_CONV NUM_RED_CONV)(REWRITE_RULE ar (CONV_RULE flat th)) in
  prove
   (`!sp pc. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
      nonoverlapping (word_sub sp (word 336),4632) (word pc,libmldsa_size) ==>
      ?delta. !e cp ms rb S flag. ensures riscv
       (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
            read PC s=word(pc+0x7658) /\ read SP s=sp /\ read A2 s=flag /\
            read(memory :> bytes32(word_add sp (word 56))) s=word_add sp (word 3456) /\
            (!j. j<4 ==> read(memory :> wbytes(word_add sp (word(64+200*j)))) s=(S:num->1600 word) j) /\ read events s=e)
       (\s. read PC s=word(pc+0x7680) /\ read(memory :> bytes32(word_add sp (word 60))) s=flag /\
            (!j. j<4 ==> read(memory :> wbytes(word_add sp (word(64+200*j)))) s=keccak_squeeze 1 (S j)) /\
            (!j. j<4 ==> read(memory :> bytes(word_add sp (word(864+864*j)),168)) s=mldsa_rv32_squeeze_blocks 168 (S j) 1) /\
            read events s=APPEND delta e /\ memaccess_inbounds delta [word_sub sp (word 336),4632;word(pc + rodata_mld_KeccakF_RoundConstants),192]
             [word_sub sp (word 336),336;word_add sp (word 60),4;word_add sp (word 64),800;word_add sp (word 864),168;
              word_add sp (word 1728),168;word_add sp (word 2592),168;word_add sp (word 3456),168])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word 336),336);
        memory :> bytes(word_add sp (word 60),4);memory :> bytes(word_add sp (word 64),800);memory :> bytes(word_add sp (word 864),168);
        memory :> bytes(word_add sp (word 1728),168);memory :> bytes(word_add sp (word 2592),168);memory :> bytes(word_add sp (word 3456),168)])`,
    X_CHOOSE_THEN `trace:int32->(num->int32)->num->num->int32->int32->(32 address_uarch_event)list` (LABEL_TAC "squeeze" o normalize)
      MLDSA_NATIVE_SHAKE128X4_SQUEEZEBLOCKS_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    WORD_FORALL_OFFSET_TAC 336 THEN X_GEN_TAC `base:int32` THEN GEN_TAC THEN REWRITE_TAC[stack] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN STRIP_TAC THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN CONV_TAC flat THEN REWRITE_TAC(ar@[KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`cp:num`;`ms:num`;`rb:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    SUBGOAL_THEN `aligned 4 (word_add base (word 400):int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--9) THEN
    RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake128x4_squeezeblocks):int32` 10 THEN
    MLDSA_SPONGE_CALL_TAC ~simps:(stack::KECCAK_READ_STATE::ar) exec "squeeze"
     [`read events s`;`word_add base (word 400):int32`;`\j. word_add base (word(1200+864*j)):int32`;`1`;
      `S:num->1600 word`;`pc:num`;`cp:num`;`ms:num`;`rb:num`;`word_add base (word 336):int32`;`read RA s`] 11 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
