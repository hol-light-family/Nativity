(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "lib/riscv/steps.ml";;

(* Start immediately after randombytes returns. Any nonzero word takes
   this path, irrespective of the bytes that the RNG left in the buffer.
   The only writes are the eight zero stores to that buffer. *)
let MLDSA_RV32_KEYPAIR_RNG_FAILURE_RULE level entry =
  let pc n = vsubst[mk_small_numeral(entry+n),`off:num`] `word(pc+off):int32` in
  let stmt = vsubst [pc 52,`start:int32`; pc 56,`fall:int32`; pc 60,`skip:int32`;
                     pc 88,`wipe:int32`; pc 148,`ret:int32`]
   `aligned 4 (word pc:int32) /\ aligned 4 ra /\ aligned 4 sp /\ aligned 4 buf /\
    nonoverlapping (buf,32) (word pc,libmldsa_size) /\
    nonoverlapping (buf,32) (word_add sp (word 48),16)
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = start /\ read SP s = buf /\ read S0 s = word_add sp (word 64) /\
          ~(read A0 s = word 0) /\ read events s = e /\
          read(memory :> bytes32(word_add sp (word 60))) s = ra /\
          read(memory :> bytes32(word_add sp (word 56))) s = r0 /\
          read(memory :> bytes32(word_add sp (word 52))) s = r1 /\
          read(memory :> bytes32(word_add sp (word 48))) s = r2)
     (\s. read PC s = ra /\ read SP s = word_add sp (word 64) /\
          read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\
          C_RETURN s = word 0xfffffffd /\ read(memory :> bytes256 buf) s = word 0 /\
          read events s = APPEND
            [EventJump(ret,ra,T); EventLoad(word_add sp (word 48),4);
             EventLoad(word_add sp (word 52),4); EventLoad(word_add sp (word 56),4);
             EventLoad(word_add sp (word 60),4); EventStore(word_add buf (word 12),4);
             EventStore(word_add buf (word 8),4); EventStore(word_add buf (word 4),4);
             EventStore(buf,4); EventStore(word_add buf (word 28),4);
             EventStore(word_add buf (word 24),4); EventStore(word_add buf (word 20),4);
             EventStore(word_add buf (word 16),4); EventJump(skip,wipe,T);
             EventJump(start,fall,F)] e)
     (MAYCHANGE [PC;SP;RA;S0;S1;S2;A0;A1] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(buf,32)])` in
  let exec = MLDSA_SIGNING_EXEC ("mldsa" ^ string_of_int level ^ "_keypair") (entry,entry+152) in
  prove(list_mk_forall([`e:(32 address_uarch_event)list`;`pc:num`;`buf:int32`;`sp:int32`;
                        `ra:int32`;`r0:int32`;`r1:int32`;`r2:int32`],stmt),
    REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--19) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[C_RETURN; RISCV_JALR_ALIGNED_MASK_WORD; APPEND] THEN
    CONV_TAC (READ_MEMORY_SPLIT_CONV 3) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV);;

let MLDSA44_KEYPAIR_RNG_FAILURE_RETURN  = assuming_proofs (fun () ->
  MLDSA_RV32_KEYPAIR_RNG_FAILURE_RULE 44 (layout "mldsa44_keypair"));;

let MLDSA65_KEYPAIR_RNG_FAILURE_RETURN  = assuming_proofs (fun () ->
  MLDSA_RV32_KEYPAIR_RNG_FAILURE_RULE 65 (layout "mldsa65_keypair"));;

let MLDSA87_KEYPAIR_RNG_FAILURE_RETURN  = assuming_proofs (fun () ->
  MLDSA_RV32_KEYPAIR_RNG_FAILURE_RULE 87 (layout "mldsa87_keypair"));;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

(* Stop at the first call to keypair_internal on success, and at the
   caller's return address on RNG failure. Both paths can therefore be
   proved directly from the public entry using just the external RNG. *)
let mldsa_rv32_keypair_dispatch_events = new_definition
 `mldsa_rv32_keypair_dispatch_events entry core rng pc (stackpointer:int32) ra failed =
   let sp = word_sub stackpointer (word 64):int32 in
   let buf = word_and sp (word 4294967264) in
   let ip = \n. word(pc+(entry+n)):int32 in
   let prefix = APPEND (rng pc buf (word 32:int32) (ip 52))
     [EventJump(ip 48,word(pc + plt_randombytes),T);EventStore(word_add sp (word 48),4);
      EventStore(word_add sp (word 52),4);EventStore(word_add sp (word 56),4);
      EventStore(word_add sp (word 60),4)] in
   if failed then APPEND
     [EventJump(ip 148,ra,T);EventLoad(word_add sp (word 48),4);EventLoad(word_add sp (word 52),4);
      EventLoad(word_add sp (word 56),4);EventLoad(word_add sp (word 60),4);
      EventStore(word_add buf (word 12),4);EventStore(word_add buf (word 8),4);
      EventStore(word_add buf (word 4),4);EventStore(buf,4);
      EventStore(word_add buf (word 28),4);EventStore(word_add buf (word 24),4);
      EventStore(word_add buf (word 20),4);EventStore(word_add buf (word 16),4);
      EventJump(ip 60,ip 88,T);EventJump(ip 52,ip 56,F)] prefix
   else APPEND [EventJump(ip 80,word(pc+core),T);EventJump(ip 52,ip 64,T)] prefix`;;

let mldsa_keypair_public_dispatch level entry core =
  let num = mk_small_numeral in
  let stm = vsubst[num entry,`entry:num`;num core,`core:num`]
   `!mr ea el ev. randombytes_safety_contract mr ea el ev
     ==> ?trace. !e pk sk pc mc mf stackpointer ra buf r0 r1 r2.
         aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\ aligned 4 mr /\
         aligned 16 stackpointer /\ aligned 4 ra /\
         word_and (word_sub stackpointer (word 64)) (word 4294967264) = buf /\
         nonoverlapping (buf,32) (word_sub stackpointer (word 16),16) /\
         ALLPAIRS nonoverlapping [buf,32;word_sub stackpointer (word 16),16] [word pc,libmldsa_size;ea,el]
         ==> ensures riscv
          (\s. ALL (\(p,bs). bytes_loaded s p bs)
                 (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32))) /\
               read PC s = word(pc+entry) /\ read RA s = ra /\ read SP s = stackpointer /\
               C_ARGUMENTS [pk;sk] s /\ read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\
               read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
          (\s. ?failed.
               (if failed then read PC s = ra /\ C_RETURN s = word 0xfffffffd /\
                    read SP s = stackpointer /\ read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\
                    read(memory :> bytes256 buf) s = word 0
                else read PC s = word(pc+core) /\ read RA s = word(pc+(entry+84)) /\ read SP s = buf /\
                     C_ARGUMENTS [pk;sk;buf] s /\ read S0 s = stackpointer /\
                     read S1 s = sk /\ read S2 s = pk /\
                     ALL (\(p,bs). bytes_loaded s p bs)
                       (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr))) /\
               read events s = APPEND (trace pc stackpointer ra failed) e /\
               memaccess_inbounds (trace pc stackpointer ra failed)
                 [buf,32;word_sub stackpointer (word 16),16;ea,el;word(pc + got_randombytes),4]
                 [buf,32;word_sub stackpointer (word 16),16])
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2] ,,
           MAYCHANGE [memory :> bytes(buf,32);memory :> bytes(word_sub stackpointer (word 16),16)])` in
  let exec = MLDSA_SIGNING_EXEC ("mldsa" ^ string_of_int level ^ "_keypair") (entry,entry+152) in
  let trace = REWRITE_TAC[mldsa_rv32_keypair_dispatch_events;LET_DEF;LET_END_DEF;GSYM APPEND_ASSOC;APPEND;
                    WORD_RULE `word_sub (word_add sp (word 64)) (word 64):int32 = sp`] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC in
  prove(stm, REPEAT GEN_TAC THEN
    DISCH_THEN(fun h -> let th = MATCH_MP (SPEC_ALL MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE) h in
      X_CHOOSE_THEN (mk_var("rng",type_of(fst(dest_exists(concl th))))) (LABEL_TAC "rng") th) THEN
    W(fun (asl,_) -> let f = find (fun v -> name_of v = "rng") (frees(concl(assoc "rng" asl))) in
      EXISTS_TAC(list_mk_icomb "mldsa_rv32_keypair_dispatch_events" [num entry;num core;f])) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`pk:int32`;`sk:int32`;`pc:num`;`mc:int32`;`mf:int32`] THEN
    WORD_FORALL_OFFSET_TAC 64 THEN
    MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`;`buf:int32`;`r0:int32`;`r1:int32`;`r2:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;
      WORD_RULE `word_sub (word_add sp (word 64)) (word 64):int32 = sp`;
      WORD_RULE `word_sub (word_add sp (word 64)) (word 16):int32 = word_add sp (word 48)`] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun h -> let th = MP (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) (CONJ (MATCH_MP (SPEC `pc:num` RISCV_PAGE_ALIGNED_PC)
      (ASSUME `aligned 4096 (word pc:int32)`)) h) in ASSUME_TAC th) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_RANDOMBYTES) THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    SUBGOAL_THEN `aligned 16 (buf:int32)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `buf:int32`
      then SUBST1_TAC(SYM th) else failwith "RNG buffer") THEN MATCH_ACCEPT_TAC MLDSA_SIGNING_BUF_ALIGNED; ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--12) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_randombytes):int32` 13 THEN
    MLDSA_SIGNING_CALL_TAC exec "rng" [`read events s`;`pc:num`;`read A0 s`;`read A1 s`;`read RA s`] 14 THEN
    ASM_CASES_TAC `read A0 s14 = word 0` THENL
     [RV32_IMAGE_STEPS_TAC exec (15--19) THEN RV32_JALR_STEP_TAC exec
       (vsubst[num core,`off:num`] `word(pc+off):int32`) 20 THEN
      RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s20:riscvstate` THEN
      ENSURES_FINAL_STATE_TAC THEN EXISTS_TAC `F` THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      ASM_REWRITE_TAC[] THEN trace;
      RV32_IMAGE_STEPS_TAC exec (15--33) THEN ENSURES_FINAL_STATE_TAC THEN EXISTS_TAC `T` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [CONV_TAC (READ_MEMORY_SPLIT_CONV 3) THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;trace]]);;

let MLDSA44_KEYPAIR_RNG_DISPATCH  = assuming_proofs (fun () ->
  mldsa_keypair_public_dispatch 44 (layout "mldsa44_keypair") (layout "mldsa44_keypair_internal"));;

let MLDSA65_KEYPAIR_RNG_DISPATCH  = assuming_proofs (fun () ->
  mldsa_keypair_public_dispatch 65 (layout "mldsa65_keypair") (layout "mldsa65_keypair_internal"));;

let MLDSA87_KEYPAIR_RNG_DISPATCH  = assuming_proofs (fun () ->
  mldsa_keypair_public_dispatch 87 (layout "mldsa87_keypair") (layout "mldsa87_keypair_internal"));;
