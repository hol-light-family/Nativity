(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_z_65_87_spec.ml";;

(* The row-count branch follows the packing call. Both source
   pointers advance by one 256-coefficient polynomial on either edge. *)
let mldsa_signing_store_z name entry callee loop lanes ctlen tmpoff index src1 srcy limit pack =
  let n=mk_small_numeral in
  let at=vsubst[n entry,`entry:num`;n(entry+28),`ret:num`;n(entry+44),`next:num`;
    n callee,`callee:num`;n loop,`loop:num`;n lanes,`lanes:num`;n ctlen,`ctlen:num`;n tmpoff,`tmpoff:num`;
    index,`idx:(riscvstate,int32)component`;src1,`src1:(riscvstate,int32)component`;
    srcy,`srcy:(riscvstate,int32)component`;limit,`limit:(riscvstate,int32)component`] in
  let last=prove(at `!row. row<lanes ==> ((word(row+1):int32)=word lanes <=> ~(row+1<lanes))`,
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]) in
  let exec=MLDSA_SIGNING_EXEC name (entry,entry+44) in
  prove(at `!sig pc sp row p1 py.
    let d=word_add sig (word(ctlen+640*row)):int32 and a=word_add sp (word tmpoff):int32 in
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ row<lanes /\
    nonoverlapping (d,640) (word_sub sp (word 16),16) /\
    ALLPAIRS nonoverlapping [d,640;word_sub sp (word 16),16] [a,1024;word pc,libmldsa_size] ==>
    ?delta. !e z mc mf rb. ensures riscv
     (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
          read PC s=word(pc+entry) /\ read SP s=sp /\ read S1 s=sig /\ read idx s=(word row:int32) /\
          read src1 s=(p1:int32) /\ read srcy s=(py:int32) /\ read limit s=(word lanes:int32) /\
          (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s=z j) /\ read events s=e)
     (\s. read PC s=word(if row+1<lanes then pc+loop else pc+next) /\
          read idx s=word(row+1) /\ read src1 s=word_add p1 (word 1024) /\ read srcy s=word_add py (word 1024) /\
          (!j. j<640 ==> read(memory :> bytes8(word_add d (word j))) s=mld_polyz_pack_19 z j) /\
          read events s=APPEND delta e /\ memaccess_inbounds delta [a,1024;d,640;word_sub sp (word 16),16]
                                                                [d,640;word_sub sp (word 16),16])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [idx;src1;srcy] ,,
      MAYCHANGE [memory :> bytes(d,640);memory :> bytes(word_sub sp (word 16),16)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`pc:num`;`sig:int32`;at `word_add sp (word tmpoff):int32`;`row:num`;`sp:int32`;at `word(pc+ret):int32`] pack) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN ALIGNED_WORD_EXTENDED_TAC;
      DISCH_THEN(X_CHOOSE_THEN `digits:(32 address_uarch_event)list` (LABEL_TAC "digits"))] THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    MLDSA_SPONGE_INIT_TAC ~imports:[`mc:num`;`mf:num`;`rb:num`] [] THEN
    RV32_IMAGE_STEPS_TAC exec (1--6) THEN RV32_JALR_STEP_TAC exec (at `word(pc+callee):int32`) 7 THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s7:riscvstate` THEN
    REMOVE_THEN "digits" (MP_TAC o SPECL [`read events s7`;`z:num->int32`;`mc:num`;`mf:num`;`rb:num`]) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s8" THEN
    RV32_IMAGE_STEPS_TAC exec (9--12) THEN
    MP_TAC(SPEC `row:num` last) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD]) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[];MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_STORE_Z_AND_ADVANCE  = assuming_proofs (fun () ->
  mldsa_signing_store_z "sign_store_z_65" 0xec58 (layout "mldsa65_pack_sig_z") 0xeb98 5 48
    0xbd20 `S8` `S9` `S10` `S11`
    MLDSA_NATIVE_PACK_SIG_Z_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_STORE_Z_AND_ADVANCE  = assuming_proofs (fun () ->
  mldsa_signing_store_z "sign_store_z_87" 0x1357c (layout "mldsa87_pack_sig_z") 0x134bc 7 64
    0x13d20 `S7` `S8` `S9` `S3`
    MLDSA_NATIVE_PACK_SIG_Z_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
