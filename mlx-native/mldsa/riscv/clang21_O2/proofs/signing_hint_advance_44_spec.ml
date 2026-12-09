(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_norm_44_spec.ml";;

(* The two norm checks succeeded. Add the row in place, advance the
   three vector cursors, and follow the actual loop branch. *)
let mldsa_sign44_advance_hint_row row =
  let n=mk_small_numeral in
  let p off = vsubst[n(off+1024*row),`off:num`] `word_add sp (word off):int32` in
  let at=vsubst[n(4-row),`left:num`;n(3-row),`rest:num`;n(if row=3 then 0xa8a0 else 0xa768),`next:num`;
    n(0x7920+1024*row),`dst:num`;n(0x20+1024*row),`s2:num`;n(0x1020+1024*row),`t0:num`;
    n(0x7d20+1024*row),`dst1:num`;n(0x420+1024*row),`s21:num`;n(0x1420+1024*row),`t01:num`] in
  let exec=MLDSA_SIGNING_EXEC "sign_hint_advance_44" (0xa874,0xa8a0) in
  prove(at `!sp pc. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    nonoverlapping (word_add sp (word dst),1024) (word pc,libmldsa_size) ==>
    ?delta. !e R C cp ms rb. ensures riscv
     (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
          read PC s=word(pc+0xa874) /\ read SP s=sp /\ read S3 s=word left /\ read S11 s=word_add sp (word dst) /\
          read S4 s=word_add sp (word s2) /\ read S10 s=word_add sp (word t0) /\
          (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word dst)) (word(4*i)))) s=R i) /\
          (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x8c20)) (word(4*i)))) s=C i) /\ read events s=e)
     (\s. read PC s=word(pc+next) /\ read S3 s=word rest /\ read S11 s=word_add sp (word dst1) /\
          read S4 s=word_add sp (word s21) /\ read S10 s=word_add sp (word t01) /\
          (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word dst)) (word(4*i)))) s=mld_poly_add R C i) /\
          read events s=APPEND delta e /\ memaccess_inbounds delta [word_add sp (word dst),1024;word_add sp (word 0x8c20),1024]
                                                                  [word_add sp (word dst),1024])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S4;S10;S11] ,, MAYCHANGE [memory :> bytes(word_add sp (word dst),1024)])`,
    let full=MLDSA_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_FULL in
    X_CHOOSE_THEN (mk_var("add",type_of(fst(dest_exists(concl full))))) (LABEL_TAC "add") full THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MLDSA_SPONGE_INIT_TAC [] THEN
    RV32_IMAGE_STEPS_TAC exec (1--5) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_poly_add):int32` 6 THEN
    MLDSA_SPONGE_CALL_TAC exec "add" [`read events s`;p 0x7920;`word_add sp (word 0x8c20):int32`;`R:num->int32`;`C:num->int32`;
                                       `pc:num`;`read RA s`;`cp:num`;`ms:num`;`rb:num`] 7 THEN
    RV32_IMAGE_STEPS_TAC exec (8--12) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_HINT_ROW_ADVANCE  = assuming_proofs (fun () ->
  map mldsa_sign44_advance_hint_row (0--3));;
