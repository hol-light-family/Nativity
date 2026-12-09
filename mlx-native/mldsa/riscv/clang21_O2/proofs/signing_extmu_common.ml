(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

needs "mldsa/model/mldsa_native_errors.ml";;

(* The packed s2 range is the premise of the FIPS 204 alternative hint
   identity. These are the same fields used by the Arm and x86 bridges. *)
let mldsa_signing_model level =
  let skbytes,sigbytes,l,params,declass,s2_ok = match level with
    | 44 -> 2560,2420,4,`mldsa44`,`mld_sign_declass_44`,
            `\skl:byte list. !n. n < 1024 ==> mldsa_field 3 (mldsa_slice 512 384 skl) n <= &4`
    | 65 -> 4032,3309,5,`mldsa65`,`mld_sign_declass_65`,
            `\skl:byte list. !n. n < 1536 ==> mldsa_field 4 (mldsa_slice 768 768 skl) n <= &8`
    | 87 -> 4896,4627,7,`mldsa87`,`mld_sign_declass_87`,
            `\skl:byte list. !n. n < 2048 ==> mldsa_field 3 (mldsa_slice 800 768 skl) n <= &4`
    | _ -> failwith "unsupported ML-DSA parameter set" in
  (* The tables of prepare_domain_separation_prefix that the pure and
     pre-hash signers read: its jump table and the OID records. *)
  let table name = mk_small_numeral(layout name) in
  let lvl = string_of_int level in
  [mk_small_numeral skbytes,`skbytes:num`; mk_small_numeral sigbytes,`sigbytes:num`;
   mk_small_numeral l,`l:num`;params,`params:mldsa_params`;
   declass,mk_var("declass",type_of declass);s2_ok,`s2_ok:byte list->bool`;
   table("mldsa"^lvl^"_prepare_domain_separation_prefix_jump_table"),`jump_table:num`;
   table("rodata_mld_get_hash_oid"^lvl^"_oid_map"),`oid_map:num`];;

(* A pending deterministic callee at ext = 1. The public external-mu
   wrapper supplies 64 message bytes and an empty prefix. *)
let mldsa_signing_extmu_core level callee name =
  let core_ty = `:num->int32->int32->int32->int32->num->num->bool` in
  let symbol = try mk_mconst(name,core_ty) with Failure _ -> mk_var(name,core_ty) in
  let inst = (symbol,mk_var("core",core_ty)) ::
             (mk_small_numeral callee,`callee:num`) :: mldsa_signing_model level in
  new_definition (rhs(concl(DEPTH_CONV BETA_CONV (vsubst inst
  `core depth (mf:int32) (mc:int32) (mr:int32) ea el ev <=>
  ?de. !e sig mu sk coins skl mul rndl pc sp ra.
   aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
   aligned 16 sp /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\
   LENGTH skl = skbytes /\ LENGTH mul = 64 /\ LENGTH rndl = 32 /\
   s2_ok (skl:byte list) /\
   nonoverlapping (sig,sigbytes) (word_sub sp (word depth),depth) /\
   ALLPAIRS nonoverlapping [sig,sigbytes; word_sub sp (word depth),depth]
     [mu,64; sk,skbytes; coins,32; word pc,libmldsa_size; ea,el]
   ==> ensures riscv
    (\s. ALL (\(a,bs). bytes_loaded s a bs)
           (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
         read PC s = word(pc + callee) /\ read SP s = sp /\ read RA s = ra /\
         C_ARGUMENTS [sig; mu; word 64; word 0; word 0; coins; sk; word 1] s /\
         read (memory :> bytes(ea,el)) s = ev /\
         read (memory :> bytes(mu,64)) s = num_of_bytelist mul /\
         read (memory :> bytes(sk,skbytes)) s = num_of_bytelist skl /\
         read (memory :> bytes(coins,32)) s = num_of_bytelist rndl /\
         read events s = e)
    (\s. read PC s = ra /\ ~(C_RETURN s = word 0xfffffffd) /\
         (word_zx (C_RETURN s), read (memory :> bytes(sig,sigbytes)) s) =
           mld_sign_status (mldsa_sign_mu params (SOME (mld_max_signing_attempts l))
                             skl mul rndl) /\
         (?e2. read events s = APPEND e2 e /\
               e2 = de sig mu sk coins (mld_sk_rho (\j. EL j skl))
                  ((declass:(num->byte)->num->num->num->num#num#(num->int32)#(num->byte)) (\j. EL j skl) (num_of_bytelist mul)
                                            (num_of_bytelist rndl)) pc sp ra /\
               memaccess_inbounds e2 [sig,sigbytes; mu,64; sk,skbytes; coins,32;
                 word_sub sp (word depth),depth;
                 word(pc + rodata_mld_KeccakF_RoundConstants),192; word(pc + rodata_mld_zetas),1024;
                 word(pc + got_memset),4; word(pc + got_memcpy),4; ea,el]
                 [sig,sigbytes; word_sub sp (word depth),depth]))
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(sig,sigbytes); memory :> bytes(word_sub sp (word depth),depth)])`))));;

let mldsa_signing_extmu_statement level entry core =
  let symbol = fst(strip_comb(lhs(concl(SPEC_ALL core)))) in
  let inst = (symbol,mk_var("core",type_of symbol)) ::
             (mk_small_numeral entry,`entry:num`) :: mldsa_signing_model level in
  rhs(concl(DEPTH_CONV BETA_CONV (vsubst inst
  `!depth mf mc mr ea el ev.
   (core:num->int32->int32->int32->int32->num->num->bool) depth mf mc mr ea el ev /\
   randombytes_safety_contract mr ea el ev
   ==> ?trace. !e sig mu sk skl mul pc stackpointer ra buf.
   aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
   aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\ aligned 4 mr /\
   word_and (word_sub stackpointer (word 64)) (word 4294967264) = buf /\
   LENGTH skl = skbytes /\ LENGTH mul = 64 /\
   s2_ok (skl:byte list) /\
   PAIRWISE nonoverlapping [sig,sigbytes; buf,32; word_sub stackpointer (word 20),20;
                            word_sub buf (word depth),depth] /\
   ALLPAIRS nonoverlapping [sig,sigbytes; buf,32; word_sub stackpointer (word 20),20;
                            word_sub buf (word depth),depth]
     [mu,64; sk,skbytes; word pc,libmldsa_size; ea,el]
   ==> ensures riscv
    (\s. ALL (\(a,bs). bytes_loaded s a bs)
           (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
         read PC s = word(pc + entry) /\ read SP s = stackpointer /\ read RA s = ra /\
         C_ARGUMENTS [sig; mu; sk] s /\ read (memory :> bytes(ea,el)) s = ev /\
         read (memory :> bytes(mu,64)) s = num_of_bytelist mul /\
         read (memory :> bytes(sk,skbytes)) s = num_of_bytelist skl /\ read events s = e)
    (\s. read PC s = ra /\ ?rndl. LENGTH rndl = 32 /\
         (C_RETURN s = word 0xfffffffd \/
          (word_zx (C_RETURN s), read (memory :> bytes(sig,sigbytes)) s) =
            mld_sign_status (mldsa_sign_mu params (SOME (mld_max_signing_attempts l))
                              skl mul rndl)) /\
         (?e2. read events s = APPEND e2 e /\
               e2 = trace sig mu sk (mld_sk_rho (\j. EL j skl))
                  ((declass:(num->byte)->num->num->num->num#num#(num->int32)#(num->byte)) (\j. EL j skl) (num_of_bytelist mul)
                                            (num_of_bytelist rndl))
                  pc stackpointer ra (C_RETURN s = word 0xfffffffd) /\
               memaccess_inbounds e2 [sig,sigbytes; mu,64; sk,skbytes; buf,32;
                 word_sub stackpointer (word 20),20; word_sub buf (word depth),depth;
                 word(pc + rodata_mld_KeccakF_RoundConstants),192; word(pc + rodata_mld_zetas),1024;
                 word(pc + got_memset),4; word(pc + got_memcpy),4;
                 word(pc + got_randombytes),4; ea,el]
                 [sig,sigbytes; buf,32; word_sub stackpointer (word 20),20;
                  word_sub buf (word depth),depth]))
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(sig,sigbytes); memory :> bytes(buf,32);
                memory :> bytes(word_sub stackpointer (word 20),20);
                memory :> bytes(word_sub buf (word depth),depth)])`)));;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let rv32_mldsa_extmu_events = new_definition
 `rv32_mldsa_extmu_events entry callee re de (sig:int32) (mu:int32) (sk:int32)
                         (rho:num) dc pc stackpointer ra failed =
   let sp = word_sub stackpointer (word 64):int32 in
   let buf = word_and sp (word 4294967264) in
   let ip = \ofs. word(pc + (entry + ofs)):int32 in
   let before = APPEND (re pc buf (word 32:int32) (ip 60))
       [EventJump (ip 56,word(pc + plt_randombytes),T);
        EventStore (word_add sp (word 44),4); EventStore (word_add sp (word 48),4);
        EventStore (word_add sp (word 52),4); EventStore (word_add sp (word 56),4);
        EventStore (word_add sp (word 60),4)] in
   let after = if failed then
       APPEND [EventJump(ip 68,ip 112,T); EventJump(ip 60,ip 64,F)] before
     else APPEND (de sig mu sk buf rho dc pc buf (ip 112))
       (APPEND [EventJump(ip 108,word(pc+callee),T); EventJump(ip 60,ip 72,T)] before) in
   APPEND [EventJump (ip 176,ra,T);
           EventLoad (word_add sp (word 44),4); EventLoad (word_add sp (word 48),4);
           EventLoad (word_add sp (word 52),4); EventLoad (word_add sp (word 56),4);
           EventLoad (word_add sp (word 60),4);
           EventStore (word_add buf (word 12),4); EventStore (word_add buf (word 8),4);
           EventStore (word_add buf (word 4),4); EventStore (buf,4);
           EventStore (word_add buf (word 28),4); EventStore (word_add buf (word 24),4);
           EventStore (word_add buf (word 20),4); EventStore (word_add buf (word 16),4)] after`;;

let MLDSA_EXTMU_TRACE_END_TAC =
  REWRITE_TAC[MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
    rv32_mldsa_extmu_events; LET_DEF; LET_END_DEF;
    WORD_RULE `word_sub (word_add sp (word 64)) (word 64):int32 = sp`;
    COND_ID; GSYM APPEND_ASSOC; APPEND] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC;;

let MLDSA_EXTMU_ENTER_TAC exec entry callee core_def =
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun core -> let th = REWRITE_RULE[core_def] core in
     X_CHOOSE_THEN (fst(dest_exists(concl th))) (LABEL_TAC "core") th)
   (fun rng -> let th = MATCH_MP
      (SPEC_ALL MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE) rng in
     let re = mk_var("re",type_of(fst(dest_exists(concl th)))) in
     X_CHOOSE_THEN re (LABEL_TAC "rng") th)) THEN
  W(fun (asl,_) ->
    let witnesses = map (fun (label,name) ->
      find (fun v -> name_of v = name) (frees(concl(assoc label asl))))
      ["rng","re"; "core","de"] in
    EXISTS_TAC (list_mk_icomb "rv32_mldsa_extmu_events"
                  ([mk_small_numeral entry;mk_small_numeral callee] @ witnesses))) THEN
  MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`; `sig:int32`; `mu:int32`;
                       `sk:int32`; `skl:byte list`; `mul:byte list`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`; `buf:int32`] THEN
  REPEAT GEN_TAC THEN
  MLDSA_EXTMU_INTRO_TAC 64 THEN
  RV32_IMAGE_STEPS_TAC exec (1--14) THEN
  RV32_JALR_STEP_TAC exec `word(pc + plt_randombytes):int32` 15 THEN
  MLDSA_SIGNING_CALL_TAC exec "rng"
    [`read events s`; `pc:num`; `read A0 s`; `read A1 s`; `read RA s`] 16;;

let MLDSA_EXTMU_FULL_TAC exec entry callee core_def =
  MLDSA_EXTMU_ENTER_TAC exec entry callee core_def THEN ASM_CASES_TAC `read A0 s16 = word 0` THENL
   [RV32_IMAGE_STEPS_TAC exec (17--26) THEN RV32_JALR_STEP_TAC exec (vsubst[mk_small_numeral callee,`callee:num`]`word(pc+callee):int32`) 27 THEN
    X_CHOOSE_THEN `rndl:byte list` STRIP_ASSUME_TAC
      (SPECL [`s27:riscvstate`; `buf:int32`; `32`] MLDSA_SIGNING_RND_BYTES) THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s27:riscvstate` THEN
    MLDSA_SIGNING_CALL_TAC exec "core"
      [`read events s`; `sig:int32`; `mu:int32`; `sk:int32`; `buf:int32`;
       `skl:byte list`; `mul:byte list`; `rndl:byte list`; `pc:num`; `buf:int32`; `read RA s`] 28 THEN
    RV32_IMAGE_STEPS_TAC exec (29--45) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ALL;WORD_ADD_0] THEN EXISTS_TAC `rndl:byte list` THEN ASM_REWRITE_TAC[] THEN
    MLDSA_EXTMU_TRACE_END_TAC;
    RV32_IMAGE_STEPS_TAC exec (17--36) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ALL;WORD_ADD_0] THEN EXISTS_TAC `bytelist_of_num 32 0` THEN
    REWRITE_TAC[LENGTH_BYTELIST_OF_NUM] THEN MLDSA_EXTMU_TRACE_END_TAC];;
