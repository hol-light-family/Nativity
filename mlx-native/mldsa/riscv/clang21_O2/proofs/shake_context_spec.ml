(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

(* Scalar initialization zeros the 200 state bytes and the offset word.
   Release also erases the scalar padding, or all four 200-byte states.
   Four-lane initialization is a return. Absorb_once initializes its state. *)
let mldsa_rv32_shake_clear_events = new_definition
 `mldsa_rv32_shake_clear_events entry len frame fill (a:int32) pc stackpointer ra =
   let ip = \n. word(pc+(entry+n)):int32 in
   let sp = word_sub stackpointer (word 16):int32 in
   if frame = 0 then
     APPEND (fill pc a (word 0:int32) (word len:int32) ra) [EventJump(ip 12,word(pc + plt_memset),T)]
   else APPEND [EventJump(ip 44,ra,T);EventLoad(word_add sp (word 8),4);EventLoad(word_add sp (word 12),4)]
          (APPEND (fill pc a (word 0:int32) (word len:int32) (ip 32))
             [EventJump(ip 28,word(pc + plt_memset),T);EventStore(word_add sp (word 8),4);
              EventStore(word_add sp (word 12),4)])`;;

let mldsa_rv32_shake_clear name entry len frame =
  let num = mk_small_numeral in
  let stmt = vsubst[num entry,`entry:num`;num len,`len:num`;num frame,`frame:num`]
   `!mf ea el ev. memset_full_contract mf ea el ev
    ==> ?trace. !e a pc mc mr stackpointer ra.
        aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\ aligned 4 mf /\
        aligned 16 stackpointer /\ aligned 4 ra /\
        nonoverlapping (a,len) (word_sub stackpointer (word frame),frame) /\
        ALLPAIRS nonoverlapping [word_sub stackpointer (word frame),frame; a,len] [word pc,libmldsa_size;ea,el]
        ==> ensures riscv
         (\s. ALL (\(p,bs). bytes_loaded s p bs)
               (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32))) /\
              read PC s = word(pc+entry) /\ read RA s = ra /\ read SP s = stackpointer /\
              C_ARGUMENTS [a] s /\ read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
         (\s. read PC s = ra /\
              (!i. i < len ==> read(memory :> bytes8(word_add a (word i))) s = word 0) /\
              (?e2. read events s = APPEND e2 e /\ e2 = trace a pc stackpointer ra /\
                    memaccess_inbounds e2 [a,len;word_sub stackpointer (word frame),frame;
                                           ea,el;word(pc + got_memset),4]
                                          [a,len;word_sub stackpointer (word frame),frame]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(a,len);memory :> bytes(word_sub stackpointer (word frame),frame)])` in
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+(if frame=0 then 16 else 48)) in
  let n = if frame=0 then 4 else 8 in
  prove(stmt, REPEAT GEN_TAC THEN
    DISCH_THEN(fun h -> let th = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) h in
      X_CHOOSE_THEN (mk_var("fill",type_of(fst(dest_exists(concl th))))) (LABEL_TAC "fill") th) THEN
    W(fun (asl,_) -> let fill = find (fun v -> name_of v = "fill") (frees(concl(assoc "fill" asl))) in
      EXISTS_TAC(list_mk_icomb "mldsa_rv32_shake_clear_events" [num entry;num len;num frame;fill])) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`a:int32`;`pc:num`;`mc:int32`;`mr:int32`] THEN
    (if frame=0 then ALL_TAC else WORD_FORALL_OFFSET_TAC 16) THEN
    MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES;
                WORD_SUB_0; WORD_RULE `word_sub (word_add sp (word 16)) (word 16):int32 = sp`] THEN
    STRIP_TAC THEN MLDSA_EXTMU_INIT_IMAGE_TAC THEN
    SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    RV32_IMAGE_STEPS_TAC exec (1--(n-1)) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` n THEN
    MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;`pc:num`;`read A0 s`;`read A1 s`;
                                       `read A2 s`;`read RA s`] (n+1) THEN
    (if frame=0 then ALL_TAC else RV32_IMAGE_STEPS_TAC exec (10--13)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
                mldsa_rv32_shake_clear_events; LET_DEF; LET_END_DEF; APPEND; GSYM APPEND_ASSOC;
                WORD_RULE `word_sub (word_add sp (word 16)) (word 16):int32 = sp`] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[APPEND; GSYM APPEND_ASSOC] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let MLDSA_NATIVE_SHAKE128_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_shake_clear "mldsa_shake128_init" (layout "mldsa_shake128_init") 204 0);;

let MLDSA_NATIVE_SHAKE256_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_shake_clear "mldsa_shake256_init" (layout "mldsa_shake256_init") 204 0);;

let MLDSA_NATIVE_SHAKE128_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_shake_clear "mldsa_shake128_release" (layout "mldsa_shake128_release") 208 16);;

let MLDSA_NATIVE_SHAKE256_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_shake_clear "mldsa_shake256_release" (layout "mldsa_shake256_release") 208 16);;

let MLDSA_NATIVE_SHAKE128X4_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_shake_clear "mldsa_shake128x4_release" (layout "mldsa_shake128x4_release") 800 16);;

let MLDSA_NATIVE_SHAKE256X4_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_shake_clear "mldsa_shake256x4_release" (layout "mldsa_shake256x4_release") 800 16);;

let mldsa_rv32_shake_x4_init name entry =
  let stmt = vsubst[mk_small_numeral entry,`entry:num`]
   `!e pc ra. aligned 4 (word pc:int32) /\ aligned 4 ra
     ==> ensures riscv
          (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
               read PC s = word(pc+entry) /\ read RA s = ra /\ read events s = e)
          (\s. read PC s = ra /\ read events s = CONS (EventJump(word(pc+entry),ra,T)) e)
          (MAYCHANGE [PC] ,, MAYCHANGE [events])` in
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+4) in
  prove(stmt, REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD]);;

let MLDSA_SHAKE128X4_INIT_RETURN  = assuming_proofs (fun () ->
  mldsa_rv32_shake_x4_init "mldsa_shake128x4_init" (layout "mldsa_shake128x4_init"));;

let MLDSA_SHAKE256X4_INIT_RETURN  = assuming_proofs (fun () ->
  mldsa_rv32_shake_x4_init "mldsa_shake256x4_init" (layout "mldsa_shake256x4_init"));;
