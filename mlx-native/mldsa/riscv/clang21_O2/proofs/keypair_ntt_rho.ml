(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_ntt_spec.ml";;

needs "mldsa/model/mldsa_native_polyvec.ml";;

(* Transform s1 in place, copy rho to the public key, and enter the
   multiplication and packing routine with the five actual pointers. *)
let mldsa_keypair_ntt_rho level lanes entry nttarget copycall last target s2off t0off ntt =
  let n=mk_small_numeral and spill=level=87 and rhopos=160+1024*lanes in
  let pkarg=if spill then `read(memory :> bytes32(word_add sp (word 28))) s=pk:int32` else `read S2 s=pk:int32` in
  let bind=vsubst[n(1024*lanes),`len:num`;n(256*lanes),`words:num`;n(rhopos+96),`extent:num`;n rhopos,`rhooff:num`;
    n entry,`entry:num`;n target,`target:num`;n(last+4),`ra:num`;n s2off,`s2off:num`;n t0off,`t0off:num`;
    list_mk_abs([`sp:int32`;`pk:int32`;`s:riscvstate`],pkarg),`saved:int32->int32->riscvstate->bool`;
    list_mk_abs([`pk:int32`;`s:riscvstate`],if spill then `read S5 s=pk:int32` else `T`),`holds:int32->riscvstate->bool`;
    mk_list((if spill then [`S5`] else []),`:(riscvstate,int32)component`),`extra:((riscvstate,int32)component)list`] in
  let stmt=bind `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
    !pc sp pk sk. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\
     nonoverlapping (word_sub sp (word 64),extent) (pk,32) /\
     ALLPAIRS nonoverlapping [word_sub sp (word 64),extent;pk,32] [word pc,libmldsa_size;ea,el] ==>
     ?delta. !e ms rb (X:num->int32) rho. ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) ms rb) /\
           read PC s=word(pc+entry) /\ read SP s=sp /\ read S1 s=sk /\ read S3 s=word_add sk (word s2off) /\ saved sp pk s /\
           (!i. i<words ==> read(memory :> bytes32(word_add (word_add sp (word 32)) (word(4*i)))) s=X i) /\
           read(memory :> bytes(word_add sp (word rhooff),32)) s=rho /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
      (\s. read PC s=word(pc+target) /\ read RA s=word(pc+ra) /\
           C_ARGUMENTS [word_add pk (word 32);word_add sk (word t0off);word_add sp (word 32);word_add sk (word s2off);word_add sp (word rhooff)] s /\
           (!i. i<words ==> read(memory :> bytes32(word_add (word_add sp (word 32)) (word(4*i)))) s=mld_polyvec_map mld_poly_ntt X i) /\
           read(memory :> bytes(pk,32)) s=rho /\ holds pk s /\ read events s=APPEND delta e /\
           memaccess_inbounds delta [word_sub sp (word 64),extent;pk,32;word(pc + rodata_mld_zetas),1024;word(pc + got_memcpy),4;ea,el]
                                    [word_sub sp (word 64),64;word_add sp (word 32),len;pk,32])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (extra:((riscvstate,int32)component)list) ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 64),64);memory :> bytes(word_add sp (word 32),len);memory :> bytes(pk,32)])` in
  let stmt=rhs(concl(REWRITE_CONV[AND_CLAUSES] stmt)) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open NTT/rho statement" in
  let witness name th=X_CHOOSE_THEN(mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let exec=MLDSA_SIGNING_EXEC ("keypair_ntt_rho_"^string_of_int level) (entry,last+4) in
  let ip k=vsubst[n k,`k:num`] `word(pc+k):int32` and top=`word_add base (word 64):int32` in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES;WORD_RULE `word_sub (word_add base (word 64)) (word 64):int32=base`] in
  let imports=[`val(mc:int32)`;`ms:num`;`rb:num`] in
  let c=(copycall-entry)/4+2 and j=(last-entry)/4+3 in
  let norm=CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o REWRITE_RULE ar in
  prove(stmt,witness "ntt" ntt THEN REPEAT GEN_TAC THEN
    DISCH_THEN(witness "copy" o MATCH_MP(SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL)) THEN
    X_GEN_TAC `pc:num` THEN WORD_FORALL_OFFSET_TAC 64 THEN MAP_EVERY X_GEN_TAC [`base:int32`;`pk:int32`;`sk:int32`] THEN
    REWRITE_TAC(ar@[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    MLDSA_SPONGE_INIT_TAC ~imports [] THEN RV32_IMAGE_STEPS_TAC exec [1;2] THEN RV32_JALR_STEP_TAC exec (ip nttarget) 3 THEN
    MLDSA_SPONGE_CALL_TAC ~simps:ar exec "ntt" ([`read events s`;`word_add base (word 96):int32`;`X:num->int32`;`pc:num`]@imports@[top;ip(entry+12)]) 4 THEN
    RV32_IMAGE_STEPS_TAC exec (5--(c-1)) THEN RV32_JALR_STEP_TAC exec (ip
      (layout "plt_memcpy")) c THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (mk_var("s"^string_of_int c,`:riscvstate`)) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN RULE_ASSUM_TAC norm THEN
    MLDSA_SIGNING_CALL_TAC ~simps:ar exec "copy" [`read events s`;`pc:num`;`read A0 s`;`read A1 s`;`read A2 s`;`rho:num`;`read RA s`] (c+1) THEN
    RV32_IMAGE_STEPS_TAC exec ((c+2)--(j-1)) THEN RV32_JALR_STEP_TAC exec (ip target) j THEN RULE_ASSUM_TAC norm THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
