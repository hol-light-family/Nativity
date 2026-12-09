(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

let mldsa_rv32_pack_sk_events = new_definition
 `mldsa_rv32_pack_sk_events entry copy (sk:int32) rho tr key pc stackpointer ra =
   let sp = word_sub stackpointer (word 16):int32 in
   let ip = \n. word(pc+(entry+n)):int32 in
   APPEND (copy pc (word_add sk (word 64)) tr (word 64:int32) ra)
   (APPEND [EventJump(ip 100,word(pc + plt_memcpy),T);EventLoad(sp,4);
            EventLoad(word_add sp (word 4),4);EventLoad(word_add sp (word 8),4);
            EventLoad(word_add sp (word 12),4)]
   (APPEND (copy pc (word_add sk (word 32)) key (word 32:int32) (ip 64))
   (CONS (EventJump(ip 60,word(pc + plt_memcpy),T))
   (APPEND (copy pc sk rho (word 32:int32) (ip 44))
      [EventJump(ip 40,word(pc + plt_memcpy),T);EventStore(sp,4);
       EventStore(word_add sp (word 4),4);EventStore(word_add sp (word 8),4);
       EventStore(word_add sp (word 12),4)]))))`;;

let MLDSA_RV32_PACK_SK_RULE level entry =
  let stm = vsubst[mk_small_numeral entry,`entry:num`]
   `!mc ea el ev. memcpy_full_contract mc ea el ev
     ==> ?trace. !e sk rho tr key r t k pc mf mr stackpointer ra.
       aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\ aligned 4 mc /\
       aligned 16 stackpointer /\ aligned 4 ra /\
       nonoverlapping (word_sub stackpointer (word 16),16) (sk,128) /\
       ALLPAIRS nonoverlapping [word_sub stackpointer (word 16),16; sk,128]
         [word pc,libmldsa_size; ea,el; rho,32; tr,64; key,32]
       ==> ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs)
                (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32))) /\
             read PC s = word(pc+entry) /\ read SP s = stackpointer /\ read RA s = ra /\
             C_ARGUMENTS [sk;rho;tr;key] s /\ read events s = e /\ read(memory :> bytes(ea,el)) s = ev /\
             read(memory :> bytes(rho,32)) s = r /\ read(memory :> bytes(tr,64)) s = t /\
             read(memory :> bytes(key,32)) s = k)
        (\s. read PC s = ra /\ read(memory :> bytes(sk,32)) s = r /\
             read(memory :> bytes(word_add sk (word 32),32)) s = k /\
             read(memory :> bytes(word_add sk (word 64),64)) s = t /\
             (?e2. read events s = APPEND e2 e /\ e2 = trace sk rho tr key pc stackpointer ra /\
               memaccess_inbounds e2 [sk,128;rho,32;tr,64;key,32;word_sub stackpointer (word 16),16;
                                      ea,el;word(pc + got_memcpy),4] [sk,128; word_sub stackpointer (word 16),16]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(sk,128);memory :> bytes(word_sub stackpointer (word 16),16)])` in
  let exec = MLDSA_SIGNING_EXEC ("mldsa" ^ string_of_int level ^ "_pack_sk_rho_key_tr") (entry,entry+104) in
  let call x n = MLDSA_SIGNING_CALL_TAC exec "copy" [`read events s`;`pc:num`;`read A0 s`;
                                                       `read A1 s`;`read A2 s`;x;`read RA s`] n in
  let jump n = RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` n in
  prove(stm, REPEAT GEN_TAC THEN
    DISCH_THEN(fun h -> let th = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) h in
      X_CHOOSE_THEN (mk_var("copy",type_of(fst(dest_exists(concl th))))) (LABEL_TAC "copy") th) THEN
    W(fun (asl,_) -> let copy = find (fun v -> name_of v = "copy") (frees(concl(assoc "copy" asl))) in
      EXISTS_TAC(list_mk_icomb "mldsa_rv32_pack_sk_events" [mk_small_numeral entry;copy])) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`sk:int32`;`rho:int32`;`tr:int32`;`key:int32`;
                         `r:num`;`t:num`;`k:num`;`pc:num`;`mf:int32`;`mr:int32`] THEN
    WORD_FORALL_OFFSET_TAC 16 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES;
                WORD_RULE `word_sub (word_add sp (word 16)) (word 16):int32 = sp`] THEN
    STRIP_TAC THEN MLDSA_EXTMU_INIT_IMAGE_TAC THEN
    SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
    RV32_IMAGE_STEPS_TAC exec (1--10) THEN jump 11 THEN call `r:num` 12 THEN
    RV32_IMAGE_STEPS_TAC exec (13--16) THEN jump 17 THEN call `k:num` 18 THEN
    RV32_IMAGE_STEPS_TAC exec (19--27) THEN jump 28 THEN call `t:num` 29 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
                mldsa_rv32_pack_sk_events; LET_DEF; LET_END_DEF; APPEND; GSYM APPEND_ASSOC;
                WORD_RULE `word_sub (word_add sp (word 16)) (word 16):int32 = sp`] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let MLDSA_NATIVE_PACK_SK_RHO_KEY_TR_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  MLDSA_RV32_PACK_SK_RULE 44 (layout "mldsa44_pack_sk_rho_key_tr"));;

let MLDSA_NATIVE_PACK_SK_RHO_KEY_TR_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  MLDSA_RV32_PACK_SK_RULE 65 (layout "mldsa65_pack_sk_rho_key_tr"));;

let MLDSA_NATIVE_PACK_SK_RHO_KEY_TR_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  MLDSA_RV32_PACK_SK_RULE 87 (layout "mldsa87_pack_sk_rho_key_tr"));;
