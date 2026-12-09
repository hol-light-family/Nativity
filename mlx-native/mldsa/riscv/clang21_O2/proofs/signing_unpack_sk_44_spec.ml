(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

(* unpack_sk receives its outputs in the order rho,tr,key,t0,s1,s2.
   The secret-key encoding instead begins rho,key,tr. The first eta
   decoder is entered with the 128-byte header already consumed. *)
let mldsa_signing_unpack_header name entry target skbytes =
  let at=vsubst[mk_small_numeral entry,`entry:num`;mk_small_numeral target,`target:num`;
    mk_small_numeral (entry+128),`nextpc:num`;mk_small_numeral skbytes,`sklen:num`] in
  prove (at `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
   !pc sp rho tr key t0 v1 v2 sk ms rb.
    aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
    aligned 16 sp /\ aligned 4 mc /\
    PAIRWISE nonoverlapping [sp,32;rho,32;tr,64;key,32] /\
    ALLPAIRS nonoverlapping [sp,32;rho,32;tr,64;key,32] [sk,sklen;ea,el;word pc,libmldsa_size]
    ==> ?delta. !e r k h ra saved.
      ensures riscv
        (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) ms rb) /\
             read PC s = word(pc+entry) /\ read SP s = word_add sp (word 32) /\ read RA s = ra /\
             C_ARGUMENTS [rho;tr;key;t0;v1;v2;sk] s /\
             read S0 s = saved 0 /\ read S1 s = saved 1 /\ read S2 s = saved 2 /\
             read S3 s = saved 3 /\ read S4 s = saved 4 /\ read S5 s = saved 5 /\
             read(memory :> bytes(sk,32)) s = r /\ read(memory :> bytes(word_add sk (word 32),32)) s = k /\
             read(memory :> bytes(word_add sk (word 64),64)) s = h /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = word(pc+target) /\ read RA s = word(pc+nextpc) /\ read SP s = sp /\
             C_ARGUMENTS [v1;word_add sk (word 128)] s /\
             read S0 s = t0 /\ read S1 s = sk /\ read S2 s = v2 /\ read S3 s = v1 /\
             read S4 s = key /\ read S5 s = tr /\
             read(memory :> bytes(rho,32)) s = r /\ read(memory :> bytes(key,32)) s = k /\
             read(memory :> bytes(tr,64)) s = h /\
             read(memory :> bytes32(word_add sp (word 28))) s = ra /\
             read(memory :> bytes32(word_add sp (word 24))) s = saved 0 /\
             read(memory :> bytes32(word_add sp (word 20))) s = saved 1 /\
             read(memory :> bytes32(word_add sp (word 16))) s = saved 2 /\
             read(memory :> bytes32(word_add sp (word 12))) s = saved 3 /\
             read(memory :> bytes32(word_add sp (word 8))) s = saved 4 /\
             read(memory :> bytes32(word_add sp (word 4))) s = saved 5 /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [sp,32;rho,32;tr,64;key,32;sk,sklen;word(pc + got_memcpy),4;ea,el]
                                      [sp,32;rho,32;tr,64;key,32])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5] ,,
         MAYCHANGE [memory :> bytes(sp,32);memory :> bytes(rho,32);memory :> bytes(tr,64);memory :> bytes(key,32)])`,
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+128) in
  let jump ofs = RV32_JALR_STEP_TAC exec (vsubst[mk_small_numeral ofs,`i:num`] `word(pc+i):int32`) in
  let copy dst src len data = MLDSA_SIGNING_CALL_TAC exec "copy"
    [`read events s`;`pc:num`;dst;src;len;data;`read RA s`] in
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let call = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) th in
    X_CHOOSE_THEN (mk_var("copy",type_of(fst(dest_exists(concl call))))) (LABEL_TAC "copy") call) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`ms:num`;`rb:num`]
       MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
  RV32_IMAGE_STEPS_TAC exec (1--17) THEN jump (layout "plt_memcpy") 18 THEN
  copy `rho:int32` `sk:int32` `word 32:int32` `r:num` 19 THEN
  RV32_IMAGE_STEPS_TAC exec (20--23) THEN jump (layout "plt_memcpy") 24 THEN
  copy `key:int32` `word_add sk (word 32):int32` `word 32:int32` `k:num` 25 THEN
  RV32_IMAGE_STEPS_TAC exec (26--29) THEN jump (layout "plt_memcpy") 30 THEN
  copy `tr:int32` `word_add sk (word 64):int32` `word 64:int32` `h:num` 31 THEN
  RV32_IMAGE_STEPS_TAC exec (32--34) THEN jump target 35 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_UNPACK_SK_44_CLANG21_O2_SEEDS_AND_ETA_CALL  = assuming_proofs (fun () ->
  mldsa_signing_unpack_header "unpack_sk_44_seeds" (layout "mldsa44_unpack_sk")
    (layout "mldsa44_polyvecl_unpack_eta") 2560);;
