(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_shake256_spec.ml";;

needs "mldsa/model/mldsa_native_prefix.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

(* The declassified values in the events: when the function rejects its
   inputs (255 < ctxlen), those for mld_sign_mu of the prefix with the
   length mld_domain_separation_prefix_length 12 ctxlen 64, which is 0
   then, as in the AArch64 statements. The function returns before
   signing then, and its events do not depend on them. Otherwise, those
   for the message representative that the code computes. *)

let mldsa_sign_shake_statement level entry core =
  mldsa_signing_wrapper_statement level entry core
 `!depth shake_depth mf mc mr ea el ev.
    (core:num->int32->int32->int32->int32->num->num->bool) depth mf mc mr ea el ev /\
    rv32_mldsa_shake256_64_full shake_depth mf mc mr ea el ev /\
    memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev
    ==> !sig m mlen ctx ctxlen rnd sk pc stackpointer ra buf.
     aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
     aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\
     ctxlen < 2 EXP 32 /\ mlen < 2 EXP 32 /\
     word_and (word_sub stackpointer (word 448)) (word 4294967264) = buf /\
     PAIRWISE nonoverlapping [sig,sigbytes; buf,64; word_add buf (word 64),332; word_sub stackpointer (word 28),28] /\
     ALLPAIRS nonoverlapping [sig,sigbytes; buf,64; word_add buf (word 64),332; word_sub stackpointer (word 28),28]
        [word_sub buf (word depth),depth; word_sub buf (word shake_depth),shake_depth] /\
     ALLPAIRS nonoverlapping [sig,sigbytes; buf,64; word_add buf (word 64),332; word_sub stackpointer (word 28),28;
                              word_sub buf (word depth),depth; word_sub buf (word shake_depth),shake_depth]
         [m,mlen; ctx,ctxlen; rnd,32; sk,skbytes; word pc,libmldsa_size; ea,el]
     ==> ?trace. !e ml cl rndl skl.
     LENGTH skl = skbytes /\ LENGTH ml = mlen /\ LENGTH cl = ctxlen /\ LENGTH rndl = 32 /\
     s2_ok (skl:byte list)
     ==> ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs)
             (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc+entry) /\ read SP s = stackpointer /\ read RA s = ra /\
           C_ARGUMENTS [sig;m;word mlen;ctx;word ctxlen;rnd;sk] s /\
           read (memory :> bytes(m,mlen)) s = num_of_bytelist ml /\
           read (memory :> bytes(ctx,ctxlen)) s = num_of_bytelist cl /\
           read (memory :> bytes(rnd,32)) s = num_of_bytelist rndl /\
           read (memory :> bytes(sk,skbytes)) s = num_of_bytelist skl /\
           read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\
           (word_zx (C_RETURN s),read (memory :> bytes(sig,sigbytes)) s) =
             mld_sign_status (hash_mldsa_sign params (SOME (mld_max_signing_attempts l))
                   skl (mld_prehash_oid 12) (mldsa_h ml 64) cl rndl) /\
           (?delta. read events s = APPEND delta e /\
             delta = trace (C_RETURN s) (mld_sk_rho (\i. EL i skl))
               ((declass:(num->byte)->num->num->num->num#num#(num->int32)#(num->byte)) (\i. EL i skl)
                 (if 255 < ctxlen
                  then mld_sign_mu (\j. EL (64 + j) skl) 0 0
                         (mld_domain_separation_prefix_length 12 ctxlen 64)
                         (num_of_bytelist(mld_domain_separation_prefix 12 cl (mldsa_h ml 64)))
                  else num_of_bytelist(rv32_mldsa_mu (word 0) skl
                         (mld_domain_separation_prefix 12 cl (mldsa_h ml 64)) []))
                 (num_of_bytelist rndl)) /\
             memaccess_inbounds delta [sig,sigbytes; m,mlen; ctx,ctxlen; sk,skbytes; rnd,32;
               buf,64; word_add buf (word 64),332; word_sub stackpointer (word 28),28; word_sub buf (word depth),depth;
               word_sub buf (word shake_depth),shake_depth;
               word(pc + rodata_mld_KeccakF_RoundConstants),192; word(pc + rodata_mld_zetas),1024;
               word(pc + jump_table),52; word(pc + oid_map),192;
               word(pc + got_memset),4; word(pc + got_memcpy),4; ea,el]
              [sig,sigbytes; buf,64; word_add buf (word 64),332; word_sub stackpointer (word 28),28;
               word_sub buf (word depth),depth; word_sub buf (word shake_depth),shake_depth]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(sig,sigbytes); memory :> bytes(buf,64); memory :> bytes(word_add buf (word 64),332);
         memory :> bytes(word_sub stackpointer (word 28),28);
         memory :> bytes(word_sub buf (word depth),depth); memory :> bytes(word_sub buf (word shake_depth),shake_depth)])`;;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prefix_bytes_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prefix_tables_spec.ml";;

let rv32_mldsa_shake256_sign_events = new_definition
 `rv32_mldsa_shake256_sign_events origin callee oid_addr sigbytes de hash fill copy sig m mlen ctx l sk rnd pc sp b ra
                                  (rc:int32) rho dc =
   let ip = \n. word(pc+n):int32 in
   let j = \i t taken. EventJump(ip i,ip t,taken) in
   let p = word_add b (word 64) in
   let q = word_add p (word l) in
   let at = \i. word_add sp (word i) in
   let save = [EventStore(at 420,4);EventStore(at 424,4);EventStore(at 428,4);EventStore(at 432,4);
               EventStore(at 436,4);EventStore(at 440,4);EventStore(at 444,4)] in
   let digest = APPEND (hash b m mlen pc b (ip (origin+0x54))) (CONS (j (origin+0x50) mldsa_shake256 T) save) in
   let body = if 255 < l then [j (origin+0x60) (origin+0xec) T;j (origin+0x58) (origin+0x5c) F] else
     let header = [EventStore(word_add b (word 65),1);EventStore(p,1);j (origin+0x58) (origin+0x64) T] in
     let context = if l = 0 then CONS (j (origin+0x70) (origin+0x88) T) header else
       APPEND (copy pc (word_add b (word 66)) ctx (word l:int32) (ip (origin+0x88)))
         (APPEND [j (origin+0x84) plt_memcpy T;j (origin+0x70) (origin+0x74) F] header) in
     let oid = APPEND (copy pc (word_add q (word 2)) (ip oid_addr) (word 11:int32) (ip (origin+0xa8)))
                      (CONS (j (origin+0xa4) plt_memcpy T) context) in
     let ph = APPEND (copy pc (word_add q (word 13)) b (word 64:int32) (ip (origin+0xbc)))
                     (CONS (j (origin+0xb8) plt_memcpy T) oid) in
     APPEND (if rc = word 0 then [j (origin+0x164) (origin+0x104) T;j (origin+0xe8) (origin+0x160) T]
             else [j (origin+0xe8) (origin+0xec) F])
       (APPEND (de sig p (77+l) (word 0:int32) 0 sk rnd (word 0:int32) rho dc pc b (ip (origin+0xe4)))
               (CONS (j (origin+0xe0) callee T) ph)) in
   let erase = if rc = word 0 then [] else APPEND
     (fill pc sig (word 0:int32) (word sigbytes:int32) (ip (origin+0x104))) [j (origin+0x100) plt_memset T] in
   APPEND [EventJump(ip (origin+0x15c),ra,T);EventLoad(at 420,4);EventLoad(at 424,4);
      EventLoad(at 428,4);EventLoad(at 432,4);EventLoad(at 436,4);EventLoad(at 440,4);EventLoad(at 444,4)]
    (APPEND (fill pc b (word 0:int32) (word 64:int32) (ip (origin+0x134)))
      (CONS (j (origin+0x130) plt_memset T)
        (APPEND (fill pc p (word 0:int32) (word 332:int32) (ip (origin+0x11c)))
         (CONS (j (origin+0x118) plt_memset T) (APPEND erase (APPEND body digest))))))`;;

let MLDSA_SIGN_XOF_RESULT_STMT =
 `!params bound ml cl skl rndl.
    mld_sign_status (hash_mldsa_sign params bound
                   skl (mld_prehash_oid 12) (mldsa_h ml 64) cl rndl) =
    (if 255 < LENGTH cl then (MLD_ERR_INVALID_ARG,0) else
       mld_sign_status (mldsa_sign_mu params bound skl
         (rv32_mldsa_mu (word 0) skl (mld_domain_separation_prefix 12 cl (mldsa_h ml 64)) []) rndl))`;;

let MLDSA_SIGN_XOF_RESULT = assume_spec MLDSA_SIGN_XOF_RESULT_STMT;;

let mldsa_sign_shake256_tac ?(observation=(fun t->t)) ?(result=MLDSA_SIGN_XOF_RESULT) exec origin callee data_address level core_def oid_th =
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
      | "rv32_mldsa_shake256_64_full" -> bind "hash" (REWRITE_RULE[rv32_mldsa_shake256_64_full] th)
      | "memset_full_contract" -> bind "fill" (MATCH_MP
          (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) th)
      | "memcpy_full_contract" -> bind "copy" (MATCH_MP
          (SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) th)
      | _ -> failwith "SHAKE256 prehash callee")) THEN
    MAP_EVERY X_GEN_TAC [`sig:int32`;`m:int32`;`mlen:num`;`ctx:int32`;`ctxlen:num`;
                         `rnd:int32`;`sk:int32`;`pc:num`] THEN
    WORD_FORALL_OFFSET_TAC 448 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`;`buf:int32`] THEN
    REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES;
      WORD_RULE `word_sub (word_add sp (word 448)) (word 448):int32 = sp`;
      WORD_RULE `word_sub (word_add sp (word 448)) (word 28):int32 = word_add sp (word 420)`] THEN
    STRIP_TAC THEN SUBGOAL_THEN `aligned 16 (buf:int32)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `buf:int32`
        then SUBST1_TAC(SYM th) else failwith "local SP") THEN MATCH_ACCEPT_TAC MLDSA_SIGNING_BUF_ALIGNED;
      ALL_TAC] THEN
    W(fun (asl,_) ->
      let args = map (fun n -> find (fun v -> name_of v = n) (frees(concl(assoc n asl))))
         ["de";"hash";"fill";"copy"] in
      EXISTS_TAC(list_mk_icomb "rv32_mldsa_shake256_sign_events"
        ([origin;callee;data_address;sigbytes] @ args @ [`sig:int32`;`m:int32`;`mlen:num`;`ctx:int32`;`ctxlen:num`;`sk:int32`;
                      `rnd:int32`;`pc:num`;`sp:int32`;`buf:int32`;`ra:int32`]))) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`ml:byte list`;`cl:byte list`;
                         `rndl:byte list`;`skl:byte list`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SPECL [params;bound] result;C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun reg ->
      ENSURES_PRESERVED_TAC (name_of reg ^ "_init") reg) [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] THEN
    ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP th))
      [MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET;MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY;oid_th] THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
                          MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];
      ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec (1--20) THEN
    RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256):int32` 21 THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s21:riscvstate` THEN
    MLDSA_SIGNING_CALL_TAC exec "hash"
      [`read events s`;`buf:int32`;`m:int32`;`mlen:num`;`ml:byte list`;`pc:num`;
       `buf:int32`;`read RA s`] 22 THEN
    RV32_IMAGE_STEPS_TAC exec [23;24] in

  let fill_tac =
    MLDSA_SIGNING_CALL_TAC exec "fill"
      [`read events s`;`pc:num`;`read A0 s`;`read A1 s`;`read A2 s`;`read RA s`] in

  let copy_tac x =
    MLDSA_SIGNING_CALL_TAC exec "copy"
      [`read events s`;`pc:num`;`read A0 s`;`read A1 s`;`read A2 s`;x;`read RA s`] in

  let erase_tac =
    RV32_IMAGE_STEPS_TAC exec (80--84) THEN
    RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 85 THEN
    fill_tac 86 THEN
    SUBGOAL_THEN (vsubst[sigbytes,`sigbytes:num`]
      `read (memory :> bytes(sig,sigbytes)) s86 = 0`) ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA_SIGNING_ZERO_BYTES THEN ASM_REWRITE_TAC[];ALL_TAC] in

  let return_tac =
    RV32_IMAGE_STEPS_TAC exec (90--94) THEN
    RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 95 THEN
    fill_tac 96 THEN
    RV32_IMAGE_STEPS_TAC exec (97--101) THEN
    RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 102 THEN
    fill_tac 103 THEN
    RV32_IMAGE_STEPS_TAC exec (104--114) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MLD_ERR_LITERALS] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
      rv32_mldsa_shake256_sign_events;LET_DEF;LET_END_DEF;COND_ID;GSYM APPEND_ASSOC;APPEND] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND;ADD_CLAUSES;
      WORD_ADD_0; WORD_RULE `word_add (word_add buf (word 64)) (word 2):int32 = word_add buf (word 66)`;
      WORD_RULE `word_add (word_add buf (word 64)) (word 13):int32 = word_add buf (word 77)`] in

  let invalid_tac =
    MLDSA_SIGNING_BRANCH_TAC THEN RV32_IMAGE_STEPS_TAC exec [25;26] THEN
    erase_tac THEN return_tac THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC in

  let digest_tac empty =
    RV32_IMAGE_STEPS_TAC exec (30--33) THEN MLDSA_SIGNING_BRANCH_TAC THEN
    (if empty then ALL_TAC else RV32_IMAGE_STEPS_TAC exec (34--37) THEN
      RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 38 THEN
      copy_tac `num_of_bytelist cl` 39) THEN
    RV32_IMAGE_STEPS_TAC exec (40--46) THEN
    RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 47 THEN
    let at_oid = vsubst[data_address,`oid:num`] `word(pc+oid):int32` in
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `read A1 s47` then
      let eq = prove(mk_eq(rhs(concl th),at_oid),REWRITE_TAC[WORD_ADD] THEN BITBLAST_TAC) in
      RULE_ASSUM_TAC(REWRITE_RULE[eq]) else failwith "direct OID pointer") THEN
    copy_tac `num_of_bytelist(mld_prehash_oid 12)` 48 THEN
    RV32_IMAGE_STEPS_TAC exec (49--52) THEN
    RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 53 THEN
    copy_tac `num_of_bytelist(mldsa_h ml 64)` 54 THEN
    RV32_IMAGE_STEPS_TAC exec (55--63) THEN
    RV32_JALR_STEP_TAC exec (vsubst[callee,`callee:num`]`word(pc+callee):int32`) 64 in

  let core_tac empty =
    let l = if empty then `0` else `ctxlen:num` in
    let n = if empty then `77` else `77 + ctxlen` in
    SUBGOAL_THEN `LENGTH(mldsa_h ml 64) = 64` ASSUME_TAC THENL
     [REWRITE_TAC[mldsa_h;LENGTH_LIST_OF_SEQ];ALL_TAC] THEN
    (if empty then SUBGOAL_THEN `cl:byte list = []` ASSUME_TAC THENL
       [ASM_MESON_TAC[LENGTH_EQ_NIL];ALL_TAC] else ALL_TAC) THEN
    let data = `mld_domain_separation_prefix 12 cl (mldsa_h ml 64)` in
    SUBGOAL_THEN (vsubst[n,`n:num`] `LENGTH (mld_domain_separation_prefix 12 cl (mldsa_h ml 64)) = n`)
      ASSUME_TAC THENL
     [REWRITE_TAC[mld_domain_separation_prefix; mld_prehash_oid; LENGTH; LENGTH_APPEND; ARITH] THEN
      ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN (vsubst[n,`n:num`;data,`data:byte list`]
       `read (memory :> bytes(word_add buf (word 64),n)) s64 = num_of_bytelist data`) ASSUME_TAC THENL
     [MP_TAC(SPECL [`s64:riscvstate`;`word_add buf (word 64):int32`;`12`;`cl:byte list`;
                    `mldsa_h ml 64`;l;`64`] MLDSA_SIGNING_PREFIX_HASH) THEN
      REWRITE_TAC[ARITH_RULE `2+l+11+64 = 77+l`; WORD_ADD_0; ADD_CLAUSES;
        WORD_RULE `word_add (word_add buf (word 64)) (word 1):int32 = word_add buf (word 65)`;
        WORD_RULE `word_add (word_add buf (word 64)) (word 2):int32 = word_add buf (word 66)`;
        WORD_RULE `word_add (word_add buf (word 64)) (word 13):int32 = word_add buf (word 77)`] THEN
      ASM_REWRITE_TAC[WORD_ZX_WORD;DIMINDEX_8;DIMINDEX_32;ARITH;READ_MEMORY_BYTES_TRIVIAL;
                      LENGTH; num_of_bytelist] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (if empty then UNDISCH_TAC `cl:byte list = []` THEN DISCH_THEN(K ALL_TAC) else ALL_TAC) THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s64:riscvstate` THEN
    SUBGOAL_THEN (vsubst[sigbytes,`sigbytes:num`]
      `nonoverlapping (sig,sigbytes) (word 0:int32,0) /\
        nonoverlapping (word_sub buf (word depth):int32,depth) (word 0:int32,0)`)
      STRIP_ASSUME_TAC THENL [SIMP_TAC[NONOVERLAPPING_TRIVIAL];ALL_TAC] THEN
    MLDSA_SIGNING_CALL_TAC ~simps:[LENGTH;READ_MEMORY_BYTES_TRIVIAL;num_of_bytelist]
       exec "de"
       [`read events s`;`sig:int32`;`word_add buf (word 64):int32`;n;`word 0:int32`;`0`;
        `rnd:int32`;`sk:int32`;`word 0:int32`;`skl:byte list`;data;`[]:byte list`;`rndl:byte list`;
        `pc:num`;`buf:int32`;`read RA s`] 65 THEN
    TRY (REWRITE_TAC[GSYM WORD_ADD;ADD_SYM] THEN NO_TAC) in

  let result_tac =
    FIRST_ASSUM(ASSUME_TAC o MLDSA_SIGNING_TRIM_EMPTY_READS) THEN
    let outcome = observation(vsubst[params,`params:mldsa_params`;bound,`bound:num option`]
      `mld_sign_status (mldsa_sign_mu params bound skl
        (rv32_mldsa_mu (word 0) skl (mld_domain_separation_prefix 12 cl (mldsa_h ml 64)) []) rndl)`) in
    let pair = prove(`!(a:A) (b:B) p. (a,b) = p <=> a = FST p /\ b = SND p`,
                     REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND]) in
    FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = outcome then
      STRIP_ASSUME_TAC(REWRITE_RULE[pair] th) else failwith "prehash result") THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `read A0 s65` then
      let rc = rhs(concl th) in
      SUBGOAL_THEN (mk_eq(mk_icomb(`FST`,outcome),mk_icomb(`word_zx:int32->int64`,rc))) ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      (if rc = `word 0:int32` then RV32_IMAGE_STEPS_TAC exec (66--69)
       else SUBGOAL_THEN (mk_eq(mk_icomb(`SND`,outcome),`0`)) ASSUME_TAC THENL
         [ASM_MESON_TAC[WORD_REDUCE_CONV `(word 0xfffffffc:int32) = word 0`];ALL_TAC] THEN
         RV32_IMAGE_STEPS_TAC exec [66;67] THEN erase_tac)
      else failwith "core status") THEN return_tac THEN
    ASM_REWRITE_TAC[pair] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC in

  enter_tac THEN
    SUBGOAL_THEN `val(word ctxlen:int32) = ctxlen` ASSUME_TAC THENL
     [ASM_SIMP_TAC[VAL_WORD;MOD_LT;DIMINDEX_32];ALL_TAC] THEN
    SUBGOAL_THEN `ctxlen MOD 4294967296 = ctxlen` ASSUME_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_CASES_TAC `255 < ctxlen` THENL
     [invalid_tac;
      MLDSA_SIGNING_BRANCH_TAC THEN
      SUBGOAL_THEN `ctxlen <= 255 /\ 77+ctxlen < 2 EXP 32 /\ 77+ctxlen <= 332`
        STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      let valid empty = digest_tac empty THEN core_tac empty THEN
                        result_tac in
      ASM_CASES_TAC `ctxlen=0` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN valid true;
        SUBGOAL_THEN `~(word ctxlen:int32 = word 0)` ASSUME_TAC THENL
         [ASM_MESON_TAC[VAL_WORD_0];ALL_TAC] THEN valid false]];;
