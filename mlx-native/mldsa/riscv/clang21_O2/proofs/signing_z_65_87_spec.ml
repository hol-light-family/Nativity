(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_copy_poly_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_norm_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_poly_add_sub_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_pointwise_montgomery_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_invntt_tomont_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_reduce_spec.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

(* The row pointers advance in saved registers. Only the norm decision
   enters the trace witness for this part of the attempt. *)
let mldsa_signing_larger_z name entry dstoff tmpoff choff bound reject
    src1 srcy status gate =
  let n=mk_small_numeral in
  let sites=map ((+) entry) [24;56;76;104;136;156] in
  let stop=last sites+4 in
  let at=vsubst[n entry,`entry:num`;n(stop+32),`next:num`;n dstoff,`dstoff:num`;
    n tmpoff,`tmpoff:num`;n choff,`choff:num`;n bound,`bound:num`;n reject,`reject:num`;
    src1,`src1:(riscvstate,int32)component`;srcy,`srcy:(riscvstate,int32)component`;
    status,`status:(riscvstate,int32)component`] in
  let exec=MLDSA_SIGNING_EXEC name (entry,stop) in
  let ptr k = vsubst[n k,`k:num`] `word_add sp (word k):int32` in
  let dst = ptr dstoff and tmp = ptr tmpoff and ch = ptr choff in
  let sx = at `mld_poly_of s1hat row` and yy = at `mld_poly_of y row` in
  let mul = list_mk_icomb "mld_poly_pointwise_montgomery" [sx;`cphat:num->int32`] in
  let inv = list_mk_icomb "mld_poly_invntt_tomont" [mul] in
  let sum = list_mk_icomb "mld_poly_add" [inv;yy] in
  let imports = [`val(mc:int32)`;`mf:num`;`rb:num`] in
  let witness label th = X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let call k va label args =
    let at = el k sites and prev = if k=0 then entry-4 else el (k-1) sites in
    let step va = (va-entry)/4+k+1 in
    RV32_IMAGE_STEPS_TAC exec ((step(prev+4))--(step at-1)) THEN
    RV32_JALR_STEP_TAC exec (vsubst[n va,`va:num`] `word(pc+va):int32`) (step at) THEN
    MLDSA_SPONGE_CALL_TAC exec label args (step at+1) in
  let copy k d a x = call k (layout "plt_memcpy") "copy"
    [`read events s`;d;a;x;`pc:num`;`mf:num`;`rb:num`;`sp:int32`;`read RA s`] in
  let after = (stop-entry)/4+6 in
  prove(at `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
    !pc sp p1 py bad mf rb. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\
      ALLPAIRS nonoverlapping [word_add sp (word dstoff),1024;word_add sp (word tmpoff),1024;word_sub sp (word 48),48]
                              [word pc,libmldsa_size;ea,el;p1,1024;py,1024]
      ==> ?delta. !e s1hat cphat y row. (bad <=> ~(mld_poly_chknorm (mld_sign_z s1hat cphat y row) (word bound) = word 0)) ==>
        ensures riscv
        (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) mf rb) /\
             read PC s = word(pc+entry) /\ read SP s = sp /\ read S4 s = word bound /\ read src1 s = p1 /\ read srcy s = py /\
             (!j. j<256 ==> read(memory :> bytes32(word_add p1 (word(4*j)))) s = mld_poly_of s1hat row j) /\
             (!j. j<256 ==> read(memory :> bytes32(word_add py (word(4*j)))) s = mld_poly_of y row j) /\
             (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word choff)) (word(4*j)))) s = cphat j) /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = word(if bad then pc+reject else pc+next) /\ read status s = (word 0xffffffff:int32) /\
             (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word dstoff)) (word(4*j)))) s =
                               mld_sign_z s1hat cphat y row j) /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [p1,1024;py,1024;
               word_add sp (word choff),1024;word_add sp (word dstoff),1024;word_add sp (word tmpoff),1024;
               word_sub sp (word 48),48;word(pc + rodata_mld_zetas),1024;word(pc + got_memcpy),4;ea,el]
              [word_add sp (word dstoff),1024;word_add sp (word tmpoff),1024;word_sub sp (word 48),48])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [status] ,,
         MAYCHANGE [memory :> bytes(word_add sp (word dstoff),1024);memory :> bytes(word_add sp (word tmpoff),1024);
                    memory :> bytes(word_sub sp (word 48),48)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun h -> witness "copy" (MATCH_MP (SPEC_ALL MLDSA_SIGNING_COPY_POLY_FULL) h)) THEN
    witness "mul" MLDSA_NATIVE_POLY_POINTWISE_MONTGOMERY_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    witness "inv" MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    witness "add" MLDSA_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    witness "reduce" MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN witness "gate" gate THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "decision") THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MLDSA_SPONGE_INIT_TAC ~imports [] THEN
    copy 0 dst `p1:int32` sx THEN
    call 1 (layout "mldsa_poly_pointwise_montgomery") "mul" ([`read events s`;dst;ch;
      sx;`cphat:num->int32`;`pc:num`;`read RA s`] @ imports) THEN
    call 2 (layout "mldsa_poly_invntt_tomont") "inv" ([`read events s`;dst;mul;`pc:num`] @
      imports @ [`sp:int32`;`read RA s`]) THEN
    copy 3 tmp `py:int32` yy THEN
    call 4 (layout "mldsa_poly_add") "add" ([`read events s`;dst;tmp;inv;
      yy;`pc:num`;`read RA s`] @ imports) THEN
    call 5 (layout "mldsa_poly_reduce") "reduce" ([`read events s`;dst;
      sum;`pc:num`;`read RA s`] @ imports) THEN
    MLDSA_SPONGE_CALL_TAC ~simps:[mld_sign_z;LET_DEF;LET_END_DEF] exec "gate"
      ([`read events s`;`pc:num`;`sp:int32`;dst;at `mld_sign_z s1hat cphat y row`] @ imports) (after+1) THEN
    REMOVE_THEN "decision" (fun h -> let pub = SYM(REWRITE_RULE[mld_sign_z] h) in
      RULE_ASSUM_TAC(REWRITE_RULE[pub]) THEN REWRITE_TAC[mld_sign_z;pub]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_sign_z] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_Z_ROW_AND_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_larger_z "sign_z_row_65" 0xeb98 0xbd20 0xe020 0xc120 524092 0xee30
    `S9` `S10` `S7` MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_Z_NORM_GATE);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_Z_ROW_AND_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_larger_z "sign_z_row_87" 0x134bc 0x13d20 0x16920 0x14120 524168 0x13754
    `S8` `S9` `S6` MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_Z_NORM_GATE);;
