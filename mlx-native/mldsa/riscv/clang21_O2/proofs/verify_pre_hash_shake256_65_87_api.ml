(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_65_87_layout.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_44_api.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_prefix.ml";;

needs "mldsa/lib/mldsa_native_fips204_terminates.ml";;

let verify_shake256_full_statement cfg =
  let term = verify_shake256_term cfg in
  (term `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc (sp:int32) ra sig msg ctx pk key sg (m:byte list) (cl:byte list) (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\
    LENGTH m<2 EXP 32 /\ LENGTH cl<2 EXP 32 /\
    (LENGTH cl <= 255 ==>
       mld_matrix_terminates vh_matrix_rows vh_matrix_cols (num_of_bytelist(list_of_seq key 32)) /\
       mld_poly_challenge_terminates vh_challenge_weight vh_challenge_bytes
                (num_of_bytelist(list_of_seq sg vh_challenge_bytes))) /\
    ALL (nonoverlapping (word_sub sp (word vh_frame),vh_frame))
        [word pc,libmldsa_size;pk,vh_pkbytes;sig,vh_sigbytes;msg,LENGTH m;ctx,LENGTH cl;ea,el]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b)
               (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc+vh_entry) /\ read SP s = sp /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);ctx;word(LENGTH cl);pk] s /\
           (!i. i<vh_pkbytes ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<vh_sigbytes ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m /\
           read(memory :> bytes(ctx,LENGTH cl)) s = num_of_bytelist cl /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = sp /\
           C_RETURN s =
             (if 255 < LENGTH cl then word 0xfffffff7
              else if vh_ok sg key
                ((vh_mu (word 0:int32) key ([]:byte list)
                  (mld_domain_separation_prefix 12 cl (mldsa_h m 64)) 0):num)
              then word 0 else word 0xfffffffa) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub sp (word vh_frame),vh_frame;pk,vh_pkbytes;sig,vh_sigbytes;msg,LENGTH m;ctx,LENGTH cl;
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc+vh_oid),11;
              word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub sp (word vh_frame),vh_frame])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word vh_frame),vh_frame)])`);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
  verify_shake256_full_statement verify_shake256_65;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa44_verify_projection false MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa44_verify_projection true MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
  verify_shake256_full_statement verify_shake256_87;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa44_verify_projection false MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa44_verify_projection true MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let verify_shake256_fips_statement cfg correct =
  let term = verify_shake256_term cfg in
  let correct = concl (MLD_FIPS204_DISCHARGE (ASSUME correct)) in
  let imports,body = strip_forall correct in
  let contracts,body = dest_imp body in
  let args,body = strip_forall body in
  let layout,execution = dest_imp body in
  let result = find_term
    (fun t -> is_eq t && fst(strip_comb(lhs t)) = `C_RETURN:riscvstate->int32`)
    execution in
  let status = term
    `word_zx (mld_verify_status
      (hash_mldsa_verify vh_fips_param (list_of_seq key vh_pkbytes) (mldsa_oid 12)
        (mldsa_h m 64) (list_of_seq sg vh_sigbytes) cl)):int32` in
  list_mk_forall(imports,mk_imp(contracts,
    list_mk_forall(args,mk_imp(layout,subst [status,rhs result] execution))));;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
  verify_shake256_fips_statement verify_shake256_65
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
  verify_shake256_fips_statement verify_shake256_87
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT;;

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_65_87_digest_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_65_87_core_call_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_65_87_return_spec.ml";;

let verify_shake256_api_tac cfg digest_th prefix_th core_th return_th =
    let term t = verify_shake256_term cfg
      (vsubst [mk_small_numeral(cfg.core_frame+16),`vh_local_high:num`] t) in
    let frame = cfg.core_frame + 464 in
    let exec = MLDSA_SIGNING_EXEC ("verify_pre_hash_shake256_" ^ string_of_int cfg.level ^ "_wrapper") (cfg.entry,cfg.entry+0x134) in
    let addr n =
      if n = 0 then `bottom:int32` else
      vsubst[mk_small_numeral n,`n:num`] `word_add bottom (word n):int32` in
    let offset n d = WORD_RULE(vsubst
      [addr n,`a:int32`;mk_small_numeral d,`d:num`;addr(n-d),`b:int32`]
      `word_sub a (word d) = b:int32`) in
    let pc = `pc:num` and sp = addr frame and cl = `cl:byte list` in
    let ctxlen = `LENGTH(cl:byte list)` and digest = `mldsa_h m 64` in
    let status = term `if 255 < LENGTH(cl:byte list) then word 0xfffffff7
      else if vh_ok (sg:num->byte) (key:num->byte)
        ((vh_mu (word 0:int32) key ([]:byte list)
          (mld_domain_separation_prefix 12 cl (mldsa_h m 64)) 0):num)
      then word 0 else word 0xfffffffa:int32` in
    let imports = [`ea:int32`;`el:num`;`ev:num`] in
    let mc = `mc:int32` and mf = `mf:int32` and mr = `mr:int32` in
    let contracts = ASSUME
      `memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev` in
    let digest_call = MATCH_MP (SPECL (mf::imports)
      digest_th) (CONJUNCT2 contracts) in
    let core_call = MATCH_MP (SPECL ([mc;mf] @ imports)
      core_th) contracts in
    let prefix = MATCH_MP (SPECL (mc::imports)
      prefix_th) (CONJUNCT1 contracts) in
    let finish = MATCH_MP (SPECL (mf::imports)
      return_th) (CONJUNCT2 contracts) in
    let regs = [`S0`;`S1`;`S2`;`S3`;`S4`] in
    let saved = map (fun r -> mk_var(name_of r ^ "_init",`:int32`)) regs in
    let masked = (term `word_and (word_add bottom (word vh_local_high)) (word 4294967264):int32`) in
    let mask_aligned = prove
     (`!x:int32. aligned 32 x <=> word_and x (word 31) = word 0`,
      GEN_TAC THEN REWRITE_TAC[aligned;DIVIDES_MOD] THEN
      MP_TAC(ISPECL [`x:int32`;`5`]
        (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
      CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM VAL_EQ_0;VAL_WORD;DIMINDEX_32] THEN
      SIMP_TAC[MOD_LT;ARITH_RULE `x MOD 32 < 32`;
               ARITH_RULE `x < 32 ==> x < 2 EXP 32`] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]) in
    let mask_aligned = GEN_ALL (REWRITE_RULE[GSYM mask_aligned]
      (BITBLAST_RULE
        `word_and (word_and w (word 4294967264)) (word 31):int32 = word 0`)) in
    let run off =
      let buf = addr off in
      let rules = map (offset frame) [frame;448;464;4;8;12;16;20;24] @
        [offset off 560;offset off cfg.core_frame; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
         WORD_ADD_0; LET_DEF; LET_END_DEF] in
      let normalize th = CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE rules th) in
      let tidy = [C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;
                  rv32_verify_shake256_wide_spills] @ rules in
      let pick name th =
        MP_TAC(normalize th) THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC [ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
          REPEAT CONJ_TAC THEN
          ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE
           (ASM_ARITH_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
          DISCH_THEN(X_CHOOSE_THEN
            (mk_var(name,`:(32 address_uarch_event)list`)) (LABEL_TAC name))] in
      let at label tac g =
        try tac g with Failure msg ->
          failwith (label ^ ": " ^ msg ^ "\n" ^ string_of_term(snd g)) in
      let apply name args state = at name (
        REMOVE_THEN name (MP_TAC o SPECL args) THEN ASM_REWRITE_TAC tidy THEN
        RISCV_BIGSTEP_TAC exec state THEN ASM_REWRITE_TAC tidy THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]) in
      let restore state =
        SUBGOAL_THEN (vsubst[state,`s:riscvstate`]
          `ALL (\(a,b). bytes_loaded s a b)
             (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32))
                (val(mf:int32)) (val(mr:int32)))`) ASSUME_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN NO_TAC; ALL_TAC] in
      let branch valid =
        (if valid then
           SUBGOAL_THEN
             (term `LENGTH(cl:byte list) <= 255 /\
              mld_matrix_terminates vh_matrix_rows vh_matrix_cols (num_of_bytelist(list_of_seq key 32)) /\
              mld_poly_challenge_terminates vh_challenge_weight vh_challenge_bytes
                (num_of_bytelist(list_of_seq sg vh_challenge_bytes))`)
             STRIP_ASSUME_TAC THENL
             [CONJ_TAC THENL
               [ASM_ARITH_TAC;
                FIRST_ASSUM(fun th ->
                  let guard,_ = dest_imp(concl th) in
                  if guard = `LENGTH(cl:byte list) <= 255` then MATCH_MP_TAC th
                  else failwith "sampler termination guard") THEN ASM_ARITH_TAC];
              ALL_TAC] THEN
           pick "verify" (SPECL
             [pc;sp;buf;`sig:int32`;`ctx:int32`;ctxlen;`pk:int32`;mr;
              `key:num->byte`;`sg:num->byte`;cl;digest] core_call)
         else pick "verify" (SPECL
           [pc;sp;buf;`sig:int32`;`ctx:int32`;ctxlen;`pk:int32`;mf;mr] prefix)) THEN
        EXISTS_TAC `APPEND (cleanup:(32 address_uarch_event)list)
                       (APPEND verify hash)` THEN
        GEN_TAC THEN ASM_REWRITE_TAC tidy THEN
        ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
        MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC (name_of r ^ "_init") r) regs THEN
        ENSURES_INIT_TAC "s0" THEN
        SUBGOAL_THEN
          `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
          ASSUME_TAC THENL
         [MATCH_MP_TAC (SPECL [`s0:riscvstate`;pc;`val(mc:int32)`;
            `val(mf:int32)`;`val(mr:int32)`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
          ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
        RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
        apply "hash" ([`e:(32 address_uarch_event)list`;`m:byte list`] @ saved) "s1" THEN
        at "restore after digest" (restore `s1:riscvstate`) THEN
        apply "verify"
          ([`read events (s1:riscvstate)`] @ (if valid then [] else [cl;digest]) @
           [`ra:int32`] @ saved) "s2" THEN
        (if valid then at "restore after verify" (restore `s2:riscvstate`) else ALL_TAC) THEN
        apply "cleanup" ([`read events (s2:riscvstate)`;status] @ saved) "s3" THEN
        at "final state" ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC tidy THEN
        CONJ_TAC THENL
         [MLDSA_SIGNING_TRACE_TAC;
          REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
          DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC] in
      SUBGOAL_THEN (mk_comb(`aligned 32:int32->bool`,buf)) ASSUME_TAC THENL
       [FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = masked then
          MATCH_ACCEPT_TAC (AP_TERM `aligned 32:int32->bool` th |>
            fun eq -> EQ_MP eq (SPEC (rand (rator masked)) mask_aligned))
        else failwith "SHAKE verifier local stack");
        ALL_TAC] THEN
      pick "hash" (SPECL
        [pc;sp;`ra:int32`;`sig:int32`;`msg:int32`;`LENGTH(m:byte list)`;
         `ctx:int32`;ctxlen;`pk:int32`;mc;mr] digest_call) THEN
      pick "cleanup" (SPECL [pc;sp;buf;`ra:int32`;mc;mr] finish) THEN
      ASM_CASES_TAC `255 < LENGTH(cl:byte list)` THENL [branch false;branch true] in
    REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC pc THEN
    WORD_FORALL_OFFSET_TAC frame THEN X_GEN_TAC `bottom:int32` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;offset frame frame] THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 16 (bottom:int32)` ASSUME_TAC THENL
     [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(mldsa_h m 64) = 64` ASSUME_TAC THENL
     [REWRITE_TAC[mldsa_h;LENGTH_LIST_OF_SEQ]; ALL_TAC] THEN
    MP_TAC(SPEC (addr (cfg.core_frame-336)) MLDSA_UNIFORM_LOCAL_SP) THEN ANTS_TAC THENL
     [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL [run (cfg.core_frame+16);run cfg.core_frame];;

