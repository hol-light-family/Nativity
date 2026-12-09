(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_common.ml";;

(* rndl is shared between the FIPS result and the declassification.
   On bad context and RNG failure the signature buffer must be zero.
   buf is the local 32-byte-aligned SP after the fixed 416-byte allocation. *)
let mldsa_random_sign_statement level entry core =
  mldsa_signing_wrapper_statement level entry core
 `!depth mf mc mr ea el ev.
    (core:num->int32->int32->int32->int32->num->num->bool) depth mf mc mr ea el ev /\
    memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev /\
    randombytes_safety_contract mr ea el ev
    ==> ?trace. !e sig m mlen ctx ctxlen sk ml cl skl pc stackpointer ra buf.
     aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
     aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\ aligned 4 mr /\
     mlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
     word_and (word_sub stackpointer (word 416)) (word 4294967264) = buf /\
     LENGTH skl = skbytes /\ LENGTH ml = mlen /\ LENGTH cl = ctxlen /\
     s2_ok (skl:byte list) /\
     PAIRWISE nonoverlapping [sig,sigbytes; buf,32; word_add buf (word 32),332;
         word_sub stackpointer (word 28),28; word_sub buf (word depth),depth] /\
     ALLPAIRS nonoverlapping [sig,sigbytes; buf,32; word_add buf (word 32),332;
         word_sub stackpointer (word 28),28; word_sub buf (word depth),depth]
         [m,mlen; ctx,ctxlen; sk,skbytes; word pc,libmldsa_size; ea,el]
     ==> ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs)
             (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc+entry) /\ read SP s = stackpointer /\ read RA s = ra /\
           C_ARGUMENTS [sig;m;word mlen;ctx;word ctxlen;sk] s /\
           read (memory :> bytes(m,mlen)) s = num_of_bytelist ml /\
           read (memory :> bytes(ctx,ctxlen)) s = num_of_bytelist cl /\
           read (memory :> bytes(sk,skbytes)) s = num_of_bytelist skl /\
           read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ ?rndl. LENGTH rndl = 32 /\
           (ctxlen <= 255 /\ C_RETURN s = word 0xfffffffd /\ read (memory :> bytes(sig,sigbytes)) s = 0 \/
            (word_zx (C_RETURN s),read (memory :> bytes(sig,sigbytes)) s) =
              mld_sign_status (mldsa_sign params (SOME (mld_max_signing_attempts l))
                                   skl ml cl rndl)) /\
           (?e2. read events s = APPEND e2 e /\
                 e2 = trace sig m mlen ctx ctxlen sk pc stackpointer ra
                    (mld_sk_rho (\i. EL i skl)) (C_RETURN s)
                    ((declass:(num->byte)->num->num->num->num#num#(num->int32)#(num->byte)) (\i. EL i skl) (num_of_bytelist
                      (rv32_mldsa_mu (word 0) skl ml
                        (CONS (word 0) (CONS (word ctxlen) cl)))) (num_of_bytelist rndl)) /\
                 memaccess_inbounds e2 [sig,sigbytes; m,mlen; ctx,ctxlen; sk,skbytes;
                   buf,32; word_add buf (word 32),332; word_sub stackpointer (word 28),28;
                   word_sub buf (word depth),depth;
                   word(pc + rodata_mld_KeccakF_RoundConstants),192; word(pc + rodata_mld_zetas),1024;
                   word(pc + jump_table),52; word(pc + oid_map),192;
                   word(pc + got_memset),4; word(pc + got_memcpy),4; word(pc + got_randombytes),4; ea,el]
                  [sig,sigbytes; buf,32; word_add buf (word 32),332;
                   word_sub stackpointer (word 28),28; word_sub buf (word depth),depth]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(sig,sigbytes); memory :> bytes(buf,32);
         memory :> bytes(word_add buf (word 32),332); memory :> bytes(word_sub stackpointer (word 28),28);
         memory :> bytes(word_sub buf (word depth),depth)])`;;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prefix_bytes_spec.ml";;

let rv32_mldsa_sign_events = new_definition
 `rv32_mldsa_sign_events entry callee sigbytes de fill copy rng sig m mlen ctx ctxlen sk pc stackpointer ra
                           (rho:num) (rc:int32) dc =
   let sp = word_sub stackpointer (word 416):int32 in
   let b = word_and sp (word 4294967264) in
   let p = word_add b (word 32) in
   let ip = \i. word(pc+i):int32 in
   let j = \i t taken. EventJump(ip i,ip t,taken) in
   let spill = [EventStore(word_add sp (word 388),4); EventStore(word_add sp (word 392),4);
     EventStore(word_add sp (word 396),4); EventStore(word_add sp (word 400),4);
     EventStore(word_add sp (word 404),4); EventStore(word_add sp (word 408),4);
     EventStore(word_add sp (word 412),4)] in
   let body = if 255 < ctxlen then [j (entry+0x3c) (entry+0xb8) T; j (entry+0x34) (entry+0x38) F] else
     let context = if ctxlen = 0 then [j (entry+0x54) (entry+0x6c) T] else
       APPEND (copy pc (word_add b (word 34)) ctx (word ctxlen:int32) (ip (entry+0x6c)))
              [j (entry+0x68) plt_memcpy T; j (entry+0x54) (entry+0x58) F] in
     let before = APPEND (rng pc b (word 32:int32) (ip (entry+0x7c)))
       (CONS (j (entry+0x78) plt_randombytes T) (APPEND context
        [EventStore(word_add b (word 33),1);EventStore(p,1);j (entry+0x34) (entry+0x40) T])) in
     if rc = word 0xfffffffd then APPEND [j (entry+0x84) (entry+0xb8) T;j (entry+0x7c) (entry+0x80) F] before
     else APPEND (if rc = word 0 then [j (entry+0x13c) (entry+0xd0) T;j (entry+0xb4) (entry+0x138) T]
                  else [j (entry+0xb4) (entry+0xb8) F])
       (APPEND (de sig m mlen p (2+ctxlen) sk b (word 0:int32) rho dc pc b (ip (entry+0xb0)))
               (APPEND [j (entry+0xac) callee T;j (entry+0x7c) (entry+0x88) T] before)) in
   let erase = if rc = word 0 then [] else
     APPEND (fill pc sig (word 0:int32) (word sigbytes:int32) (ip (entry+0xd0))) [j (entry+0xcc) plt_memset T] in
   APPEND [EventJump(ip (entry+0x134),ra,T);
           EventLoad(word_add sp (word 388),4); EventLoad(word_add sp (word 392),4);
           EventLoad(word_add sp (word 396),4); EventLoad(word_add sp (word 400),4);
           EventLoad(word_add sp (word 404),4); EventLoad(word_add sp (word 408),4);
           EventLoad(word_add sp (word 412),4)]
     (APPEND (fill pc p (word 0:int32) (word 332:int32) (ip (entry+0x10c)))
      (APPEND [j (entry+0x108) plt_memset T; EventStore(word_add b (word 12),4);
        EventStore(word_add b (word 8),4); EventStore(word_add b (word 4),4);
        EventStore(b,4); EventStore(word_add b (word 28),4); EventStore(word_add b (word 24),4);
        EventStore(word_add b (word 20),4); EventStore(word_add b (word 16),4)]
        (APPEND erase (APPEND body spill))))`;;

let MLDSA_SIGNING_PURE_MU_STMT =
 `!params bound skl ml cl ctxlen rndl.
     LENGTH cl = ctxlen /\ ctxlen <= 255 ==>
     mldsa_sign params bound skl ml cl rndl =
     mldsa_sign_mu params bound skl
       (rv32_mldsa_mu (word 0) skl ml (CONS (word 0) (CONS (word ctxlen) cl))) rndl`;;

let MLDSA_SIGNING_PURE_MU = assume_spec MLDSA_SIGNING_PURE_MU_STMT;;

let mldsa_random_sign_tac ?(observation=(fun t->t)) ?(result=MLDSA_SIGNING_PURE_MU) ?(sign=mldsa_sign) exec entry callee level core_def =
  let model = mldsa_signing_model level in
  let entry = mk_small_numeral entry and callee = mk_small_numeral callee in
  let sigbytes = rev_assoc `sigbytes:num` model and params = rev_assoc `params:mldsa_params` model in
  let bound = vsubst model `SOME (mld_max_signing_attempts l)` in
  let enter_tac =
    let bind name th =
      let f = mk_var(name,type_of(fst(dest_exists(concl th)))) in
      X_CHOOSE_THEN f (LABEL_TAC name) th in
    let binds f = DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN f) in
    REPEAT GEN_TAC THEN binds (fun th -> match name_of(fst(strip_comb(concl th))) with
     | n when n = name_of(fst(strip_comb(lhs(concl(SPEC_ALL core_def))))) -> bind "de" (REWRITE_RULE[core_def] th)
     | "memset_full_contract" -> bind "fill" (MATCH_MP
         (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) th)
     | "memcpy_full_contract" -> bind "copy" (MATCH_MP
         (SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) th)
     | "randombytes_safety_contract" -> bind "rng" (MATCH_MP
         (SPEC_ALL MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE) th)
     | _ -> failwith "signing callee") THEN
    W(fun (asl,_) -> let args = map (fun n ->
      find (fun v -> name_of v = n) (frees(concl(assoc n asl)))) ["de";"fill";"copy";"rng"] in
      EXISTS_TAC(list_mk_icomb "rv32_mldsa_sign_events" ([entry;callee;sigbytes] @ args))) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`sig:int32`;`m:int32`;`mlen:num`;
       `ctx:int32`;`ctxlen:num`;`sk:int32`;`ml:byte list`;`cl:byte list`;`skl:byte list`;`pc:num`] THEN
    WORD_FORALL_OFFSET_TAC 416 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`;`buf:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI;
                ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES;
                WORD_RULE `word_sub (word_add sp (word 416)) (word 416):int32 = sp`;
                WORD_RULE `word_sub (word_add sp (word 416)) (word 28):int32 = word_add sp (word 388)`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `val(word ctxlen:int32) = ctxlen` ASSUME_TAC THENL
     [ASM_SIMP_TAC[VAL_WORD; MOD_LT; DIMINDEX_32]; ALL_TAC] THEN
    SUBGOAL_THEN `ctxlen MOD 4294967296 = ctxlen` ASSUME_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun reg -> ENSURES_PRESERVED_TAC (name_of reg ^ "_init") reg)
              [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] THEN
    ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP th))
       [MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET; MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY;
        MLDSA_NATIVE_CLANG21_O2_GOT_RANDOMBYTES] THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
                          MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    SUBGOAL_THEN `aligned 16 (buf:int32)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `buf:int32`
       then SUBST1_TAC(SYM th) else failwith "local SP") THEN MATCH_ACCEPT_TAC MLDSA_SIGNING_BUF_ALIGNED;
      ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--14) in

  let memset_tac n =
    MLDSA_SIGNING_CALL_TAC exec "fill"
      [`read events s`;`pc:num`;`read A0 s`;`read A1 s`;`read A2 s`;`read RA s`] n in

  let erase_tac =
    RV32_IMAGE_STEPS_TAC exec (70--74) THEN
    RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 75 THEN
    memset_tac 76 THEN
    SUBGOAL_THEN (vsubst[sigbytes,`sigbytes:num`] `read (memory :> bytes(sig,sigbytes)) s76 = 0`) ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA_SIGNING_ZERO_BYTES THEN ASM_REWRITE_TAC[]; ALL_TAC] in

  let return_tac =
    RV32_IMAGE_STEPS_TAC exec (80--93) THEN
    RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 94 THEN
    memset_tac 95 THEN
    RV32_IMAGE_STEPS_TAC exec (96--106) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] in

  let trace_end_tac =
    REWRITE_TAC[MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
      rv32_mldsa_sign_events; LET_DEF; LET_END_DEF;
      WORD_RULE `word_sub (word_add sp (word 416)) (word 416):int32 = sp`;
      COND_ID; GSYM APPEND_ASSOC; APPEND] THEN
    CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC in

  let invalid_ctx_tac =
    MLDSA_SIGNING_BRANCH_TAC THEN RV32_IMAGE_STEPS_TAC exec [15;16] THEN
    erase_tac THEN return_tac THEN
    EXISTS_TAC `bytelist_of_num 32 0` THEN
    ASM_REWRITE_TAC[LENGTH_BYTELIST_OF_NUM; sign; mld_sign_status;
                    MLD_ERR_LITERALS] THEN
    CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN
    trace_end_tac in

  let rng_tac empty =
    RV32_IMAGE_STEPS_TAC exec (20--25) THEN MLDSA_SIGNING_BRANCH_TAC THEN
    (if empty then ALL_TAC else
      RV32_IMAGE_STEPS_TAC exec (26--29) THEN
      RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 30 THEN
      MLDSA_SIGNING_CALL_TAC exec "copy"
        [`read events s`;`pc:num`;`read A0 s`;`read A1 s`;`read A2 s`;
         `num_of_bytelist cl`;`read RA s`] 31) THEN
    RV32_IMAGE_STEPS_TAC exec (32--34) THEN
    RV32_JALR_STEP_TAC exec `word(pc + plt_randombytes):int32` 35 THEN
    MLDSA_SIGNING_CALL_TAC exec "rng"
      [`read events s`;`pc:num`;`read A0 s`;`read A1 s`;`read RA s`] 36 in

  let rng_error_tac =
    RV32_IMAGE_STEPS_TAC exec (37--39) THEN
    erase_tac THEN return_tac THEN
    EXISTS_TAC `bytelist_of_num 32 0` THEN
    ASM_REWRITE_TAC[LENGTH_BYTELIST_OF_NUM; GSYM NOT_LT] THEN trace_end_tac in

  let core_tac empty =
    RV32_IMAGE_STEPS_TAC exec (37--46) THEN
    RV32_JALR_STEP_TAC exec (vsubst[callee,`callee:num`]`word(pc+callee):int32`) 47 THEN
    X_CHOOSE_THEN `rndl:byte list` STRIP_ASSUME_TAC
      (SPECL [`s47:riscvstate`; `buf:int32`; `32`] MLDSA_SIGNING_RND_BYTES) THEN
    let l = if empty then `0` else `ctxlen:num` in
    let pref = vsubst[l,`l:num`] `CONS (word 0:byte) (CONS (word l) cl)` in
    let slen = vsubst[l,`l:num`] `2+l:num` in
    SUBGOAL_THEN (vsubst [l,`l:num`;pref,`prel:byte list`]
       `read (memory :> bytes(word_add buf (word 32),2+l)) s47 = num_of_bytelist prel`)
      ASSUME_TAC THENL
     [MP_TAC(SPECL [`s47:riscvstate`;`word_add buf (word 32):int32`;`cl:byte list`;
                     `[]:byte list`;l] MLDSA_SIGNING_PREFIX_PURE) THEN
      (if empty then SUBGOAL_THEN `cl:byte list = []` SUBST_ALL_TAC THENL
         [ASM_MESON_TAC[LENGTH_EQ_NIL]; ALL_TAC] else ALL_TAC) THEN
      ASM_REWRITE_TAC[WORD_RULE `word_add (word_add b (word 32)) (word 1):int32 = word_add b (word 33)`;
        WORD_RULE `word_add (word_add b (word 32)) (word 2):int32 = word_add b (word 34)`;
        mld_domain_separation_prefix; READ_MEMORY_BYTES_TRIVIAL; num_of_bytelist;
        LENGTH; WORD_ZX_WORD; DIMINDEX_8; DIMINDEX_32; ARITH];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s47:riscvstate` THEN
    MLDSA_SIGNING_CALL_TAC ~simps:[LENGTH; ADD_CLAUSES; ARITH_RULE `SUC (SUC n) = 2 + n`]
      exec "de"
      [`read events s`;`sig:int32`;`m:int32`;`mlen:num`;`word_add buf (word 32):int32`;
       slen;`buf:int32`;`sk:int32`;`word 0:int32`;`skl:byte list`;`ml:byte list`;
       pref;`rndl:byte list`;`pc:num`;`buf:int32`;`read RA s`] 48 THEN
    TRY (REWRITE_TAC[GSYM WORD_ADD; ADD_SYM] THEN NO_TAC) in

  let core_result_tac empty =
    let l = if empty then `0` else `ctxlen:num` in
    let outcome = observation(vsubst[l,`l:num`;params,`params:mldsa_params`;bound,`bound:num option`]
      `mld_sign_status (mldsa_sign_mu params bound skl
        (rv32_mldsa_mu (word 0) skl ml (CONS (word 0) (CONS (word l) cl))) rndl)`) in
    let pair = prove(`!(a:A) (b:B) p. (a,b) = p <=> a = FST p /\ b = SND p`,
                     REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND]) in
    FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = outcome then
      STRIP_ASSUME_TAC(REWRITE_RULE[pair] th) else failwith "sign result") THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `read A0 s48` then
      let rc = rhs(concl th) in
      SUBGOAL_THEN (mk_eq(mk_icomb(`FST`,outcome),mk_icomb(`word_zx:int32->int64`,rc))) ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      (if rc = `word 0:int32` then RV32_IMAGE_STEPS_TAC exec (50--53)
       else SUBGOAL_THEN (mk_eq(mk_icomb(`SND`,outcome),`0`)) ASSUME_TAC THENL
         [ASM_MESON_TAC[WORD_REDUCE_CONV `(word 0xfffffffc:int32) = word 0`]; ALL_TAC] THEN
         RV32_IMAGE_STEPS_TAC exec [50;51] THEN erase_tac)
      else failwith "callee status") THEN
    return_tac THEN EXISTS_TAC `rndl:byte list` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [TRY DISJ2_TAC THEN
      MP_TAC(SPECL [params;bound;`skl:byte list`;`ml:byte list`;`cl:byte list`;l;`rndl:byte list`]
              result) THEN
      ASM_REWRITE_TAC[pair; ARITH] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      trace_end_tac] in

  let valid_ctx_tac empty =
    rng_tac empty THEN ASM_CASES_TAC `read A0 s36 = word 0` THENL
     [core_tac empty THEN core_result_tac empty;
      rng_error_tac] in

  enter_tac THEN
    ASM_CASES_TAC `255 < ctxlen` THENL
     [invalid_ctx_tac;
      MLDSA_SIGNING_BRANCH_TAC THEN
      SUBGOAL_THEN `ctxlen <= 255 /\ 2 + ctxlen < 2 EXP 32` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `ctxlen = 0` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN valid_ctx_tac true;
        SUBGOAL_THEN `~(word ctxlen:int32 = word 0)` ASSUME_TAC THENL
         [ASM_MESON_TAC[VAL_WORD_0]; ALL_TAC] THEN valid_ctx_tac false]];;
