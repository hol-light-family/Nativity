(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_z_spec.ml";;

(* On a successful norm check the caller passes its signature base,
   response temporary and row index to pack_sig_z. *)
let mldsa_sign44_store_z row entry =
  let n = mk_small_numeral in
  let at = vsubst[n row,`row:num`;n entry,`entry:num`;n(entry+28),`next:num`;n(32+576*row),`off:num`] in
  let exec = MLDSA_SIGNING_EXEC ("sign_store_z_" ^ string_of_int row) (entry,entry+28) in
  prove(at `!sig pc sp. let d = word_add sig (word off):int32 and a = word_add sp (word 0x7120):int32 in
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    nonoverlapping (d,576) (word_sub sp (word 16),16) /\
    ALLPAIRS nonoverlapping [d,576;word_sub sp (word 16),16] [a,1024;word pc,libmldsa_size] ==>
    ?delta. !e z mc mf mr. ensures riscv
     (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
          read PC s = word(pc+entry) /\ read SP s = sp /\ read S1 s = sig /\
          (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = z j) /\ read events s = e)
     (\s. read PC s = word(pc+next) /\
          (!j. j<576 ==> read(memory :> bytes8(word_add d (word j))) s = mld_polyz_pack_17 z j) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [a,1024;d,576;word_sub sp (word 16),16] [d,576;word_sub sp (word 16),16])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(d,576);memory :> bytes(word_sub sp (word 16),16)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`pc:num`;`sig:int32`;`word_add sp (word 0x7120):int32`;n row;`sp:int32`;at `word(pc+next):int32`]
      MLDSA_NATIVE_PACK_SIG_Z_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES;GSYM (NUM_EXP_CONV `2 EXP 32`)] THEN
      REPEAT CONJ_TAC THEN ALIGNED_WORD_EXTENDED_TAC;
      DISCH_THEN(X_CHOOSE_THEN `pack:(32 address_uarch_event)list` (LABEL_TAC "pack"))] THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    MLDSA_SPONGE_INIT_TAC ~imports:[`mc:num`;`mf:num`;`mr:num`] [] THEN
    RV32_IMAGE_STEPS_TAC exec (1--6) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa44_pack_sig_z):int32` 7 THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s7:riscvstate` THEN
    REMOVE_THEN "pack" (MP_TAC o SPECL [`read events s7`;`z:num->int32`;`mc:num`;`mf:num`;`mr:num`]) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s8" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_STORE_Z0  = assuming_proofs (fun () ->
  mldsa_sign44_store_z 0 0xa490);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_STORE_Z1  = assuming_proofs (fun () ->
  mldsa_sign44_store_z 1 0xa574);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_STORE_Z2  = assuming_proofs (fun () ->
  mldsa_sign44_store_z 2 0xa650);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_STORE_Z3  = assuming_proofs (fun () ->
  mldsa_sign44_store_z 3 0xa72c);;
