(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_poly_add_sub_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

let mldsa_signing_advance_hint_row name rows entry loop dst t0 tmp countreg dstreg s2reg t0reg row =
  let n=mk_small_numeral in
  let p off=vsubst[n(off+1024*row),`off:num`] `word_add sp (word off):int32` in
  let at=vsubst[n entry,`entry:num`;n(rows-row),`left:num`;n(rows-row-1),`rest:num`;
    n(if row=rows-1 then entry+44 else loop),`next:num`;
    n(dst+1024*row),`dst:num`;n(32+1024*row),`s2:num`;n(t0+1024*row),`t0:num`;
    n(dst+1024*(row+1)),`dst1:num`;n(32+1024*(row+1)),`s21:num`;n(t0+1024*(row+1)),`t01:num`;
    n tmp,`tmpoff:num`;countreg,`countreg:(riscvstate,int32)component`;dstreg,`dstreg:(riscvstate,int32)component`;
    s2reg,`s2reg:(riscvstate,int32)component`;t0reg,`t0reg:(riscvstate,int32)component`] in
  let exec=MLDSA_SIGNING_EXEC name (entry,entry+44) in
  prove(at `!sp pc. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    nonoverlapping (word_add sp (word dst),1024) (word pc,libmldsa_size) ==>
    ?delta. !e R C cp ms rb. ensures riscv
     (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
          read PC s=word(pc+entry) /\ read SP s=sp /\ read countreg s=(word left:int32) /\ read dstreg s=word_add sp (word dst) /\
          read s2reg s=word_add sp (word s2) /\ read t0reg s=word_add sp (word t0) /\
          (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word dst)) (word(4*i)))) s=R i) /\
          (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word tmpoff)) (word(4*i)))) s=C i) /\ read events s=e)
     (\s. read PC s=word(pc+next) /\ read countreg s=(word rest:int32) /\ read dstreg s=word_add sp (word dst1) /\
          read s2reg s=word_add sp (word s21) /\ read t0reg s=word_add sp (word t01) /\
          (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word dst)) (word(4*i)))) s=mld_poly_add R C i) /\
          read events s=APPEND delta e /\ memaccess_inbounds delta [word_add sp (word dst),1024;word_add sp (word tmpoff),1024]
                                                                  [word_add sp (word dst),1024])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [countreg;s2reg;t0reg;dstreg] ,, MAYCHANGE [memory :> bytes(word_add sp (word dst),1024)])`,
    let full=MLDSA_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_FULL in
    X_CHOOSE_THEN (mk_var("add",type_of(fst(dest_exists(concl full))))) (LABEL_TAC "add") full THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MLDSA_SPONGE_INIT_TAC [] THEN
    RV32_IMAGE_STEPS_TAC exec (1--5) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_poly_add):int32` 6 THEN
    MLDSA_SPONGE_CALL_TAC exec "add" [`read events s`;p dst;at `word_add sp (word tmpoff):int32`;`R:num->int32`;`C:num->int32`;
                                       `pc:num`;`read RA s`;`cp:num`;`ms:num`;`rb:num`] 7 THEN
    RV32_IMAGE_STEPS_TAC exec (8--12) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_HINT_ROW_ADVANCE  = assuming_proofs (fun () ->
  map (mldsa_signing_advance_hint_row "sign_hint_advance_65" 6 0xedac 0xeca4 0xc520 0x1820 0xe020
    `S6` `S9` `S10` `S8`) (0--5));;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_HINT_ROW_ADVANCE  = assuming_proofs (fun () ->
  map (mldsa_signing_advance_hint_row "sign_hint_advance_87" 8 0x136d0 0x135c8 0x14520 0x2020 0x16920
    `S10` `S8` `S9` `S7`) (0--7));;
