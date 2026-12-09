(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_common.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_prefix.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

(* The declassified values in the events: when the function rejects its
   inputs (h = 0 or a prefix length of 0), those for mld_sign_mu of the
   prefix with the length mld_domain_separation_prefix_length h ctxlen
   phlen, as in the AArch64 statements. The function returns before
   signing then, and its events do not depend on them. Otherwise, those
   for the message representative that the code computes. *)

let mldsa_sign_prehash_statement level entry core slots =
  vsubst [mk_small_numeral slots,`slots:num`] (mldsa_signing_wrapper_statement level entry core
 `!depth mf mc mr ea el ev.
    (core:num->int32->int32->int32->int32->num->num->bool) depth mf mc mr ea el ev /\
    memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev
    ==> !sig ph phlen ctx ctxlen rnd sk h pc stackpointer ra buf.
     aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
     aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\
     h < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\ phlen < 2 EXP 32 /\
     word_and (word_sub stackpointer (word 384)) (word 4294967264) = buf /\
     PAIRWISE nonoverlapping [sig,sigbytes; buf,332; word_sub stackpointer (word 24),24] /\
     ALLPAIRS nonoverlapping [sig,sigbytes; buf,332; word_sub stackpointer (word 24),24]
        [word_sub buf (word depth),depth; word_sub buf (word 32),32] /\
     ALLPAIRS nonoverlapping [sig,sigbytes; buf,332; word_sub stackpointer (word 24),24;
                              word_sub buf (word depth),depth; word_sub buf (word 32),32]
         [ph,phlen; ctx,ctxlen; rnd,32; sk,skbytes; word pc,libmldsa_size; ea,el]
     ==> ?trace. !e pl cl rndl skl.
     LENGTH skl = skbytes /\ LENGTH pl = phlen /\ LENGTH cl = ctxlen /\ LENGTH rndl = 32 /\
     s2_ok (skl:byte list)
     ==> ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs)
             (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc+entry) /\ read SP s = stackpointer /\ read RA s = ra /\
           C_ARGUMENTS [sig;ph;word phlen;ctx;word ctxlen;rnd;sk;word h] s /\
           read (memory :> bytes(ph,phlen)) s = num_of_bytelist pl /\
           read (memory :> bytes(ctx,ctxlen)) s = num_of_bytelist cl /\
           read (memory :> bytes(rnd,32)) s = num_of_bytelist rndl /\
           read (memory :> bytes(sk,skbytes)) s = num_of_bytelist skl /\
           read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\
           (word_zx (C_RETURN s),read (memory :> bytes(sig,sigbytes)) s) =
             (if mld_prehash_valid h phlen then mld_sign_status
                 (hash_mldsa_sign params (SOME (mld_max_signing_attempts l))
                    skl (mld_prehash_oid h) pl cl rndl)
              else (MLD_ERR_INVALID_ARG,0)) /\
           (?delta. read events s = APPEND delta e /\
             delta = trace (C_RETURN s) (mld_sk_rho (\i. EL i skl))
               ((declass:(num->byte)->num->num->num->num#num#(num->int32)#(num->byte)) (\i. EL i skl)
                 (if h = 0 \/ mld_domain_separation_prefix_length h ctxlen phlen = 0
                  then mld_sign_mu (\j. EL (64 + j) skl) 0 0
                         (mld_domain_separation_prefix_length h ctxlen phlen)
                         (num_of_bytelist(mld_domain_separation_prefix h cl pl))
                  else num_of_bytelist(rv32_mldsa_mu (word 0) skl
                         (mld_domain_separation_prefix h cl pl) []))
                 (num_of_bytelist rndl)) /\
             memaccess_inbounds delta [sig,sigbytes; ph,phlen; ctx,ctxlen; sk,skbytes; rnd,32;
               buf,332; word_sub stackpointer (word 24),24; word_sub buf (word depth),depth;
               word_sub buf (word 32),32;
               word(pc + rodata_mld_KeccakF_RoundConstants),192; word(pc + rodata_mld_zetas),1024;
               word(pc + jump_table),52; word(pc + oid_map),192; word(pc+slots),48;
               word(pc + got_memset),4; word(pc + got_memcpy),4; ea,el]
              [sig,sigbytes; buf,332; word_sub stackpointer (word 24),24;
               word_sub buf (word depth),depth; word_sub buf (word 32),32]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(sig,sigbytes); memory :> bytes(buf,332);
         memory :> bytes(word_sub stackpointer (word 24),24);
         memory :> bytes(word_sub buf (word depth),depth); memory :> bytes(word_sub buf (word 32),32)])`);;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let rv32_mldsa_prehash_sign_events = new_definition
 `rv32_mldsa_prehash_sign_events origin callee prefix_entry sigbytes de fill prefix sig sk rnd h n pc sp buf ra (rc:int32) rho dc =
   let ip = \i. word(pc+i):int32 in
   let j = \i t taken. EventJump(ip i,ip t,taken) in
   let save = [EventStore(word_add sp (word 360),4); EventStore(word_add sp (word 364),4);
               EventStore(word_add sp (word 368),4); EventStore(word_add sp (word 372),4);
               EventStore(word_add sp (word 376),4); EventStore(word_add sp (word 380),4)] in
   let entry = if h = 0 then [j (origin+0x2c) (origin+0x7c) T] else
     APPEND (CONS (if n = 0 then j (origin+0x48) (origin+0x7c) T else j (origin+0x48) (origin+0x4c) F) prefix)
            [j (origin+0x44) prefix_entry T;j (origin+0x2c) (origin+0x30) F] in
   let call = if h = 0 \/ n = 0 then [] else
     APPEND (if rc = word 0 then [j (origin+0xd8) (origin+0x94) T;j (origin+0x78) (origin+0xd4) T]
             else [j (origin+0x78) (origin+0x7c) F])
      (APPEND (de sig buf n (word 0:int32) 0 sk rnd (word 0:int32) rho dc pc buf (ip (origin+0x74)))
              [j (origin+0x70) callee T]) in
   let wipe = if rc = word 0 then [] else
     APPEND (fill pc sig (word 0:int32) (word sigbytes:int32) (ip (origin+0x94))) [j (origin+0x90) plt_memset T] in
   APPEND [EventJump(ip (origin+0xd0),ra,T);
           EventLoad(word_add sp (word 360),4);EventLoad(word_add sp (word 364),4);
           EventLoad(word_add sp (word 368),4);EventLoad(word_add sp (word 372),4);
           EventLoad(word_add sp (word 376),4);EventLoad(word_add sp (word 380),4)]
     (APPEND (fill pc buf (word 0:int32) (word 332:int32) (ip (origin+0xac)))
       (CONS (j (origin+0xa8) plt_memset T) (APPEND wipe (APPEND call (APPEND entry save)))))`;;

let MLDSA_SIGN_PH_LENGTH_STMT =
 `!h l n. mld_domain_separation_prefix_length h l n <= 332`;;

let MLDSA_SIGN_PH_LENGTH = assume_spec MLDSA_SIGN_PH_LENGTH_STMT;;

let MLDSA_SIGN_PH_RESULT_STMT =
 `!params bound h pl cl skl rndl.
     (if mld_prehash_valid h (LENGTH pl) then mld_sign_status
         (hash_mldsa_sign params bound
                   skl (mld_prehash_oid h) pl cl rndl)
      else (MLD_ERR_INVALID_ARG,0)) =
     (if h = 0 \/ mld_domain_separation_prefix_length h (LENGTH cl) (LENGTH pl) = 0
      then (MLD_ERR_INVALID_ARG,0)
      else mld_sign_status (mldsa_sign_mu params bound
        skl (rv32_mldsa_mu (word 0) skl (mld_domain_separation_prefix h cl pl) []) rndl))`;;

let MLDSA_SIGN_PH_RESULT = assume_spec MLDSA_SIGN_PH_RESULT_STMT;;

let mldsa_sign_prehash_tac ?(observation=(fun t->t)) ?(result=MLDSA_SIGN_PH_RESULT) exec origin callee data_address level core_def prefix_th =
  let model = mldsa_signing_model level in
  let origin = mk_small_numeral origin and callee = mk_small_numeral callee
  and data_address = mk_small_numeral data_address in
  let sigbytes = rev_assoc `sigbytes:num` model and params = rev_assoc `params:mldsa_params` model in
  let bound = vsubst model `SOME (mld_max_signing_attempts l)` in
  let enter_tac =
    let bind label th = X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th)))))
                                     (LABEL_TAC label) th in
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (fun th ->
      match name_of(fst(strip_comb(concl th))) with
      | n when n = name_of(fst(strip_comb(lhs(concl(SPEC_ALL core_def))))) -> bind "de" (REWRITE_RULE[core_def] th)
      | "memset_full_contract" -> bind "fill" (MATCH_MP
          (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) th)
      | "memcpy_full_contract" -> LABEL_TAC "copy" (MATCH_MP
          (SPEC_ALL prefix_th) th)
      | _ -> failwith "prehash callee")) THEN
    MAP_EVERY X_GEN_TAC [`sig:int32`;`ph:int32`;`phlen:num`;`ctx:int32`;`ctxlen:num`;
                         `rnd:int32`;`sk:int32`;`h:num`;`pc:num`] THEN
    WORD_FORALL_OFFSET_TAC 384 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`;`buf:int32`] THEN
    REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES;
      WORD_RULE `word_sub (word_add sp (word 384)) (word 384):int32 = sp`;
      WORD_RULE `word_sub (word_add sp (word 384)) (word 24):int32 = word_add sp (word 360)`] THEN
    STRIP_TAC THEN SUBGOAL_THEN `aligned 16 (buf:int32)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `buf:int32`
      then SUBST1_TAC(SYM th) else failwith "local SP") THEN MATCH_ACCEPT_TAC MLDSA_SIGNING_BUF_ALIGNED;
      ALL_TAC] THEN
    USE_THEN "copy" (MP_TAC o SPECL [`buf:int32`;`ph:int32`;`phlen:num`;`ctx:int32`;`ctxlen:num`;
                                     `h:num`;`pc:num`;`buf:int32`;(vsubst[origin,`origin:num`]`word(pc+(origin+72)):int32` |> rhs o concl o (DEPTH_CONV NUM_ADD_CONV))]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN ALIGNED_WORD_EXTENDED_TAC;
      ALL_TAC] THEN DISCH_THEN(bind "prefix") THEN
    W(fun (asl,_) ->
      let args = map (fun n -> find (fun v -> name_of v = n) (frees(concl(assoc n asl))))
                     ["de";"fill";"prefix"] in
      EXISTS_TAC(list_mk_icomb "rv32_mldsa_prehash_sign_events"
        ([origin;callee;data_address;sigbytes] @ args @ [`sig:int32`;`sk:int32`;`rnd:int32`;`h:num`;
           `mld_domain_separation_prefix_length h ctxlen phlen`;`pc:num`;`sp:int32`;`buf:int32`;`ra:int32`]))) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`pl:byte list`;`cl:byte list`;
                         `rndl:byte list`;`skl:byte list`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [params;bound;`h:num`;`pl:byte list`;`cl:byte list`;`skl:byte list`;`rndl:byte list`]
            result) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun reg ->
      ENSURES_PRESERVED_TAC (name_of reg ^ "_init") reg) [`S0`;`S1`;`S2`;`S3`;`S4`] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
        ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
                          MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];
      ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec (1--12) in

  let memset_tac =
    MLDSA_SIGNING_CALL_TAC exec "fill"
       [`read events s`;`pc:num`;`read A0 s`;`read A1 s`;`read A2 s`;`read RA s`] in

  let erase_tac =
    RV32_IMAGE_STEPS_TAC exec (40--44) THEN
    RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 45 THEN
    memset_tac 46 THEN
    SUBGOAL_THEN (vsubst[sigbytes,`sigbytes:num`]
      `read (memory :> bytes(sig,sigbytes)) s46 = 0`) ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA_SIGNING_ZERO_BYTES THEN ASM_REWRITE_TAC[];ALL_TAC] in

  let return_tac =
    RV32_IMAGE_STEPS_TAC exec (50--54) THEN
    RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 55 THEN
    memset_tac 56 THEN
    RV32_IMAGE_STEPS_TAC exec (57--66) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MLD_ERR_LITERALS] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
      rv32_mldsa_prehash_sign_events;LET_DEF;LET_END_DEF;COND_ID;GSYM APPEND_ASSOC;APPEND] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND] in

  let prefix_tac =
    RV32_IMAGE_STEPS_TAC exec (13--17) THEN
    RV32_JALR_STEP_TAC exec (vsubst[data_address,`target:num`]`word(pc+target):int32`) 18 THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s18:riscvstate` THEN
    MLDSA_SIGNING_CALL_TAC ~simps:[LET_DEF;LET_END_DEF] exec "prefix"
      [`read events s`;`cl:byte list`;`pl:byte list`;`val(mf:int32)`;`val(mr:int32)`] 19 THEN
    RV32_IMAGE_STEPS_TAC exec [20] THEN MLDSA_SIGNING_BRANCH_TAC in

  let core_tac =
    let n = `mld_domain_separation_prefix_length h ctxlen phlen` in
    SUBGOAL_THEN (vsubst [n,`n:num`] `n < 2 EXP 32 /\ val(word n:int32) = n`)
      STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONJ_TAC THENL
       [ASM_ARITH_TAC;MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC];ALL_TAC] THEN
    SUBGOAL_THEN (vsubst [n,`n:num`] `~(word n:int32 = word 0)`) ASSUME_TAC THENL
     [ASM_MESON_TAC[VAL_WORD_0];ALL_TAC] THEN
    prefix_tac THEN
    RV32_IMAGE_STEPS_TAC exec (21--29) THEN
    RV32_JALR_STEP_TAC exec (vsubst[callee,`callee:num`]`word(pc+callee):int32`) 30 THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s30:riscvstate` THEN
    MP_TAC(SPECL [`h:num`;`cl:byte list`;`pl:byte list`] LENGTH_MLD_DOMAIN_SEPARATION_PREFIX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN (vsubst[sigbytes,`sigbytes:num`]
      `nonoverlapping (sig,sigbytes) (word 0:int32,0) /\
        nonoverlapping (word_sub buf (word depth):int32,depth) (word 0:int32,0)`)
      STRIP_ASSUME_TAC THENL [SIMP_TAC[NONOVERLAPPING_TRIVIAL];ALL_TAC] THEN
    MLDSA_SIGNING_CALL_TAC ~simps:[LENGTH; READ_MEMORY_BYTES_TRIVIAL; num_of_bytelist] exec "de"
      [`read events s`;`sig:int32`;`buf:int32`;n;`word 0:int32`;`0`;`rnd:int32`;
       `sk:int32`;`word 0:int32`;`skl:byte list`;`mld_domain_separation_prefix h cl pl`;
       `[]:byte list`;`rndl:byte list`;`pc:num`;`buf:int32`;`read RA s`] 31 in

  let result_tac =
    FIRST_ASSUM(ASSUME_TAC o MLDSA_SIGNING_TRIM_EMPTY_READS) THEN
    let outcome = observation(vsubst[params,`params:mldsa_params`;bound,`bound:num option`]
      `mld_sign_status (mldsa_sign_mu params bound skl
        (rv32_mldsa_mu (word 0) skl (mld_domain_separation_prefix h cl pl) []) rndl)`) in
    let pair = prove(`!(a:A) (b:B) p. (a,b) = p <=> a = FST p /\ b = SND p`,
                     REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND]) in
    FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = outcome then
      STRIP_ASSUME_TAC(REWRITE_RULE[pair] th) else failwith "prehash result") THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `read A0 s31` then
      let rc = rhs(concl th) in
      SUBGOAL_THEN (mk_eq(mk_icomb(`FST`,outcome),mk_icomb(`word_zx:int32->int64`,rc))) ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      (if rc = `word 0:int32` then RV32_IMAGE_STEPS_TAC exec (32--35)
       else SUBGOAL_THEN (mk_eq(mk_icomb(`SND`,outcome),`0`)) ASSUME_TAC THENL
         [ASM_MESON_TAC[WORD_REDUCE_CONV `(word 0xfffffffc:int32) = word 0`];ALL_TAC] THEN
         RV32_IMAGE_STEPS_TAC exec [32;33] THEN erase_tac)
      else failwith "core status") THEN return_tac THEN
    ASM_REWRITE_TAC[pair] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC in

  enter_tac THEN
    SUBGOAL_THEN `val(word h:int32) = h` ASSUME_TAC THENL
     [ASM_SIMP_TAC[VAL_WORD; MOD_LT; DIMINDEX_32]; ALL_TAC] THEN
    ASM_CASES_TAC `h = 0` THENL
     [MLDSA_SIGNING_BRANCH_TAC THEN erase_tac THEN return_tac THEN
      DISCHARGE_MEMACCESS_INBOUNDS_TAC;
      SUBGOAL_THEN `~(word h:int32 = word 0)` ASSUME_TAC THENL [ASM_MESON_TAC[VAL_WORD_0];ALL_TAC] THEN
      MLDSA_SIGNING_BRANCH_TAC THEN
      MP_TAC (SPECL [`h:num`;`ctxlen:num`;`phlen:num`] MLDSA_SIGN_PH_LENGTH) THEN DISCH_TAC THEN
      ASM_CASES_TAC `mld_domain_separation_prefix_length h ctxlen phlen = 0` THENL
       [prefix_tac THEN erase_tac THEN return_tac THEN
      DISCHARGE_MEMACCESS_INBOUNDS_TAC;
        core_tac THEN result_tac]];;
