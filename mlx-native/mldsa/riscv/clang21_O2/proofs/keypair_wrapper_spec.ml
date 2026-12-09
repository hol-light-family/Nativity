(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

(* The deterministic call is an internal obligation. Its trace may depend
   on rho and the accepted-nibble decisions of the secret eta samplers.
   The caller reads 32 fresh bytes only on RNG success. *)
let mldsa_rv32_keypair_core =
 `?de. !e pk sk buf seed pc sp ra.
    aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
    aligned 16 sp /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\
    seed < 2 EXP 256 /\ term seed /\ mld_matrix_terminates k l (rho seed) /\
    PAIRWISE nonoverlapping [pk,pklen; sk,sklen; buf,32; word_sub sp (word depth),depth] /\
    ALLPAIRS nonoverlapping [pk,pklen; sk,sklen; word_sub sp (word depth),depth]
                             [word pc,libmldsa_size; ea,el]
    ==> ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs)
             (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32))) /\
           read PC s = word(pc + core) /\ read SP s = sp /\ read RA s = ra /\
           C_ARGUMENTS [pk; sk; buf] s /\ read (memory :> bytes(ea,el)) s = ev /\
           read (memory :> bytes(buf,32)) s = seed /\ read events s = e)
      (\s. read PC s = ra /\
           read (memory :> bytes(pk,pklen)) s = num_of_bytelist(list_of_seq (pkey seed) pklen) /\
           read (memory :> bytes(sk,sklen)) s = num_of_bytelist(list_of_seq (skey seed) sklen) /\
           (?e2. read events s = APPEND e2 e /\
                 e2 = de pk sk buf (rho seed) (dc seed:num->bool list) pc sp ra /\
                 memaccess_inbounds e2 [pk,pklen; sk,sklen; buf,32; word_sub sp (word depth),depth;
                   word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024; word(pc + got_memset),4; word(pc + got_memcpy),4; ea,el]
                   [pk,pklen; sk,sklen; word_sub sp (word depth),depth]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(pk,pklen); memory :> bytes(sk,sklen);
                  memory :> bytes(word_sub sp (word depth),depth)])`;;

let mldsa_rv32_keypair_stmt =
 `!depth (mf:int32) (mc:int32) (mr:int32) ea el ev.
    internal /\ randombytes_safety_contract mr ea el ev
    ==> ?trace. !e pk sk pc stackpointer ra buf.
    aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
    aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\ aligned 4 mr /\
    word_and (word_sub stackpointer (word 64)) (word 4294967264) = buf /\
    (!seed. seed < 2 EXP 256 ==> term seed /\ mld_matrix_terminates k l (rho seed)) /\
    PAIRWISE nonoverlapping [pk,pklen; sk,sklen; buf,32; word_sub stackpointer (word 16),16;
                             word_sub buf (word depth),depth] /\
    ALLPAIRS nonoverlapping [pk,pklen; sk,sklen; buf,32; word_sub stackpointer (word 16),16;
                             word_sub buf (word depth),depth] [word pc,libmldsa_size; ea,el]
    ==> ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs)
             (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32))) /\
           read PC s = word(pc + entry) /\ read SP s = stackpointer /\ read RA s = ra /\
           C_ARGUMENTS [pk;sk] s /\ read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ ?seed. seed < 2 EXP 256 /\
           (C_RETURN s = word 0xfffffffd \/
            C_RETURN s = word 0 /\
            read (memory :> bytes(pk,pklen)) s = num_of_bytelist(list_of_seq (pkey seed) pklen) /\
            read (memory :> bytes(sk,sklen)) s = num_of_bytelist(list_of_seq (skey seed) sklen)) /\
           (?e2. read events s = APPEND e2 e /\
                 e2 = trace pk sk (rho seed) (dc seed:num->bool list) pc stackpointer ra
                            (C_RETURN s = word 0xfffffffd) /\
                 memaccess_inbounds e2 [pk,pklen; sk,sklen; buf,32; word_sub stackpointer (word 16),16;
                   word_sub buf (word depth),depth; word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024; word(pc + got_memset),4;
                   word(pc + got_memcpy),4; word(pc + got_randombytes),4; ea,el]
                   [pk,pklen; sk,sklen; buf,32; word_sub stackpointer (word 16),16;
                    word_sub buf (word depth),depth]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(pk,pklen); memory :> bytes(sk,sklen); memory :> bytes(buf,32);
                  memory :> bytes(word_sub stackpointer (word 16),16);
                  memory :> bytes(word_sub buf (word depth),depth)])`;;

let mldsa_rv32_keypair_events = new_definition
 `mldsa_rv32_keypair_events entry core re de (pk:int32) (sk:int32) (rho:num)
                            (dc:num->bool list) pc stackpointer ra failed =
     let sp = word_sub stackpointer (word 64):int32 in
     let buf = word_and sp (word 4294967264) in
     let ip = \n. word(pc + (entry+n)):int32 in
     let before = APPEND (re pc buf (word 32:int32) (ip 52))
       [EventJump(ip 48,word(pc + plt_randombytes),T);
        EventStore(word_add sp (word 48),4); EventStore(word_add sp (word 52),4);
        EventStore(word_add sp (word 56),4); EventStore(word_add sp (word 60),4)] in
     let after = if failed then
       APPEND [EventJump(ip 60,ip 88,T); EventJump(ip 52,ip 56,F)] before
       else APPEND (de pk sk buf rho dc pc buf (ip 84))
         (APPEND [EventJump(ip 80,word(pc+core),T); EventJump(ip 52,ip 64,T)] before) in
     APPEND [EventJump(ip 148,ra,T);
             EventLoad(word_add sp (word 48),4); EventLoad(word_add sp (word 52),4);
             EventLoad(word_add sp (word 56),4); EventLoad(word_add sp (word 60),4);
             EventStore(word_add buf (word 12),4); EventStore(word_add buf (word 8),4);
             EventStore(word_add buf (word 4),4); EventStore(buf,4);
             EventStore(word_add buf (word 28),4); EventStore(word_add buf (word 24),4);
             EventStore(word_add buf (word 20),4); EventStore(word_add buf (word 16),4)] after`;;

let MLDSA_KEYPAIR_SEED_STMT =
 `!s:riscvstate buf. ?seed. seed < 2 EXP 256 /\ read (memory :> bytes(buf,32)) s = seed`;;

let MLDSA_KEYPAIR_SEED = assume_spec MLDSA_KEYPAIR_SEED_STMT;;

let mldsa_keypair_instance level k l pklen sklen entry core =
  let num = mk_small_numeral in
  let model prefix var = mk_mconst(prefix ^ string_of_int level,type_of var),var in
  let subs = [num k,`k:num`; num l,`l:num`; num pklen,`pklen:num`; num sklen,`sklen:num`;
              num entry,`entry:num`; num core,`core:num`;
              list_mk_comb(`mld_keypair_rho`,[num k;num l]),`rho:num->num`;
              model "mld_keypair_declass_" `dc:num->num->bool list`;
              model "mld_keypair_terminates_" `term:num->bool`;
              model "mld_keypair_pk_" `pkey:num->num->byte`;
              model "mld_keypair_sk_" `skey:num->num->byte`] in
  (* Substitute the core inside the binders for its stack and imports. *)
  let vs,body = strip_forall mldsa_rv32_keypair_stmt in
  list_mk_forall(vs,vsubst subs (vsubst [mldsa_rv32_keypair_core,`internal:bool`] body));;

let MLDSA_KEYPAIR_TRACE_TAC =
  REWRITE_TAC[MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
    mldsa_rv32_keypair_events; LET_DEF; LET_END_DEF;
    WORD_RULE `word_sub (word_add sp (word 64)) (word 64):int32 = sp`;
    COND_ID; GSYM APPEND_ASSOC; APPEND] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC;;

let MLDSA_KEYPAIR_WRAPPER_TAC entry core exec =
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> X_CHOOSE_THEN (fst(dest_exists(concl th))) (LABEL_TAC "core") th)
    (fun h -> let th = MATCH_MP (SPEC_ALL MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE) h in
              X_CHOOSE_THEN (mk_var("re",type_of(fst(dest_exists(concl th))))) (LABEL_TAC "rng") th)) THEN
  W(fun (asl,_) -> let witness label n = find (fun v -> name_of v = n)
                                            (frees(concl(assoc label asl))) in
    EXISTS_TAC (list_mk_icomb "mldsa_rv32_keypair_events"
      [mk_small_numeral entry; mk_small_numeral core; witness "rng" "re"; witness "core" "de"])) THEN
  MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`; `pk:int32`; `sk:int32`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`; `buf:int32`] THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add sp (word 64)) (word 16):int32 = word_add sp (word 48)`] THEN
  MLDSA_EXTMU_INTRO_TAC 64 THEN
  RV32_IMAGE_STEPS_TAC exec (1--12) THEN
  RV32_JALR_STEP_TAC exec `word(pc + plt_randombytes):int32` 13 THEN
  MLDSA_SIGNING_CALL_TAC exec "rng" [`read events s`;`pc:num`;`read A0 s`;`read A1 s`;`read RA s`] 14 THEN
  ASM_CASES_TAC `read A0 s14 = word 0` THENL
   [RV32_IMAGE_STEPS_TAC exec (15--19) THEN
    RV32_JALR_STEP_TAC exec (vsubst[mk_small_numeral core,`n:num`] `word(pc+n):int32`) 20 THEN
    X_CHOOSE_THEN `seed:num` STRIP_ASSUME_TAC (SPECL [`s20:riscvstate`;`buf:int32`] MLDSA_KEYPAIR_SEED) THEN
    (let bound = CONV_RULE NUM_REDUCE_CONV (ASSUME `seed < 2 EXP 256`) in
    ASSUME_TAC bound THEN
    FIRST_ASSUM(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (SPEC `seed:num` th) bound)))) THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s20:riscvstate` THEN
    MLDSA_SIGNING_CALL_TAC exec "core"
      [`read events s`;`pk:int32`;`sk:int32`;`buf:int32`;`seed:num`;`pc:num`;`buf:int32`;`read RA s`] 21 THEN
    RV32_IMAGE_STEPS_TAC exec (22--38) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `seed:num` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN MLDSA_KEYPAIR_TRACE_TAC;
    RV32_IMAGE_STEPS_TAC exec (15--33) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `0` THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[] THEN MLDSA_KEYPAIR_TRACE_TAC];;

let mldsa_keypair_wrapper level k l pklen sklen entry core =
  let symbol = "mldsa" ^ string_of_int level ^ "_keypair" in
  let exec = MLDSA_SIGNING_EXEC symbol (entry,entry+152) in
  prove(mldsa_keypair_instance level k l pklen sklen entry core,
        MLDSA_KEYPAIR_WRAPPER_TAC entry core exec);;
