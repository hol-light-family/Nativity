(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_polyz_pack_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

(* pack_sig_z multiplies the row number by the encoded polynomial
   size, skips ctilde, and tail-calls the scalar encoder. *)
let mldsa_sign_pack_sig_z level entry target ct size lanes shift model full =
  let n = mk_small_numeral in
  let sub = vsubst[n entry,`entry:num`;n ct,`ctlen:num`;n size,`sz:num`;n lanes,`lanes:num`;
    fst(strip_comb(lhs(concl(SPEC_ALL model)))),`packz:(num->int32)->num->byte`] in
  let exec = MLDSA_SIGNING_EXEC ("mldsa" ^ string_of_int level ^ "_pack_sig_z") (entry,entry+28) in
  let dst = sub `word_add sig (word(ctlen+sz*i)):int32` in
  let offset = prove(vsubst[n shift,`k:num`;n size,`sz:num`;n ct,`ctlen:num`]
   `word_add (word_add sig (word_add (word_shl (word i) 9) (word_shl (word i) k))) (word ctlen):int32 =
    word_add sig (word(ctlen+sz*i))`,
    REWRITE_TAC[WORD_SHL_WORD;GSYM WORD_ADD;GSYM WORD_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_EXP_CONV) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC) in
  prove(sub `!pc sig a i sp ra. let d = word_add sig (word(ctlen+sz*i)):int32 in
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\ aligned 16 sp /\ aligned 4 ra /\ aligned 4 a /\ i<lanes /\
    nonoverlapping (d,sz) (word_sub sp (word 16),16) /\
    ALLPAIRS nonoverlapping [d,sz;word_sub sp (word 16),16] [a,1024;word pc,libmldsa_size]
    ==> ?delta. !e x mc mf rb. ensures riscv
       (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
            read PC s = word(pc+entry) /\ read RA s = ra /\ read SP s = sp /\ C_ARGUMENTS [sig;a;word i] s /\
            (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\ read events s = e)
       (\s. read PC s = ra /\ (!j. j<sz ==> read(memory :> bytes8(word_add d (word j))) s = packz x j) /\
            read events s = APPEND delta e /\ memaccess_inbounds delta [a,1024;d,sz;word_sub sp (word 16),16] [d,sz;word_sub sp (word 16),16])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(d,sz);memory :> bytes(word_sub sp (word 16),16)])`,
    X_CHOOSE_THEN (fst(dest_exists(concl full))) (LABEL_TAC "pack") full THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    MLDSA_SPONGE_INIT_TAC ~imports:[`mc:num`;`mf:num`;`rb:num`] [] THEN
    RV32_IMAGE_STEPS_TAC exec (1--6) THEN
    RV32_JALR_STEP_TAC exec (vsubst[n target,`t:num`] `word(pc+t):int32`) 7 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[offset]) THEN
    MLDSA_SPONGE_CALL_TAC exec "pack"
     [`read events s`;dst;`a:int32`;`x:num->int32`;`pc:num`;`sp:int32`;`ra:int32`;`mc:num`;`mf:num`;`rb:num`] 8 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_PACK_SIG_Z_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_sign_pack_sig_z 44 (layout "mldsa44_pack_sig_z") (layout "mldsa44_polyz_pack") 32
    576 4 6 mld_polyz_pack_17
    MLDSA_NATIVE_POLYZ_PACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
