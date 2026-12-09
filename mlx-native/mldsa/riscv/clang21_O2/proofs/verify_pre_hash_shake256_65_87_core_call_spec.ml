(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_65_87_prefix_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_87_spec.ml";;

let verify_shake256_core_call cfg prefix_th core_th =
  let term = verify_shake256_term cfg in
  let exec = MLDSA_SIGNING_EXEC ("verify_pre_hash_shake256_" ^ string_of_int cfg.level ^ "_core_return")
    (cfg.entry+0xd8,cfg.entry+0xdc) in
  prove
 ((term `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\
                     memset_full_contract mf ea el ev
    ==> !pc sp buf sig ctx ctxlen pk (mr:int32) key sg cl digest.
      aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
      aligned 16 buf /\ aligned 4 mc /\ aligned 4 mf /\
      ctxlen <= 255 /\ LENGTH cl = ctxlen /\ LENGTH digest = 64 /\
      mld_matrix_terminates vh_matrix_rows vh_matrix_cols (num_of_bytelist(list_of_seq key 32)) /\
      mld_poly_challenge_terminates vh_challenge_weight vh_challenge_bytes
                (num_of_bytelist(list_of_seq sg vh_challenge_bytes)) /\
      ALLPAIRS nonoverlapping
        [word_add buf (word 64),332; word_sub buf (word vh_core_frame),vh_core_frame]
        [buf,64; word_sub sp (word 24),24; ctx,ctxlen;
         sig,vh_sigbytes; pk,vh_pkbytes; word pc,libmldsa_size; ea,el]
      ==> ?delta. !e ra r0 r1 r2 r3 r4.
        ensures riscv
          (\s. ALL (\(a,bs). bytes_loaded s a bs)
                   (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
               read PC s = word(pc+vh_digest_return) /\ read SP s = buf /\
               read S0 s = sp /\ read S1 s = pk /\ read S2 s = sig /\
               read S3 s = word ctxlen /\ read S4 s = ctx /\
               (!i. i < vh_pkbytes ==> read (memory :> bytes8(word_add pk (word i))) s = key i) /\
               (!i. i < vh_sigbytes ==> read (memory :> bytes8(word_add sig (word i))) s = sg i) /\
               read (memory :> bytes(ctx,ctxlen)) s = num_of_bytelist cl /\
               read (memory :> bytes(buf,64)) s = num_of_bytelist digest /\
               rv32_verify_shake256_wide_spills s sp ra r0 r1 r2 r3 r4 /\
               read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
          (\s. ALL (\(a,bs). bytes_loaded s a bs)
                   (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
               read PC s = word(pc+vh_cleanup) /\ read SP s = buf /\ read S0 s = sp /\
               read S1 s =
                 (if vh_ok sg key
                       ((vh_mu (word 0:int32) key ([]:byte list)
                          (mld_domain_separation_prefix 12 cl digest) 0):num)
                  then word 0 else word 0xfffffffa) /\
               read (memory :> bytes(buf,64)) s = num_of_bytelist digest /\
               rv32_verify_shake256_wide_spills s sp ra r0 r1 r2 r3 r4 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read events s = APPEND delta e /\
               memaccess_inbounds delta
                 [word_sub buf (word vh_core_frame),vh_core_frame; word_add buf (word 64),332;
                  buf,64; ctx,ctxlen; sig,vh_sigbytes; pk,vh_pkbytes; ea,el;
                  word(pc+vh_oid),11; word(pc + rodata_mld_KeccakF_RoundConstants),192; word(pc + rodata_mld_zetas),1024;
                  word(pc + got_memset),4; word(pc + got_memcpy),4]
                 [word_sub buf (word vh_core_frame),vh_core_frame; word_add buf (word 64),332])
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S4] ,,
           MAYCHANGE [memory :> bytes(word_sub buf (word vh_core_frame),vh_core_frame);
                      memory :> bytes(word_add buf (word 64),332)])`),
  let contracts = ASSUME
    `memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev` in
  let imports = [`ea:int32`;`el:num`;`ev:num`] in
  let msg = `mld_domain_separation_prefix 12 cl digest` in
  let tidy = [C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;
              rv32_verify_shake256_wide_spills;LENGTH;CONJUNCT1 num_of_bytelist;
              READ_MEMORY_BYTES_TRIVIAL] in
  let pick name th =
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES;LENGTH] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE
       (ASM_ARITH_TAC THEN NO_TAC) ORELSE
       (MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[] THEN NO_TAC) ORELSE
       NONOVERLAPPING_TAC);
      DISCH_THEN(X_CHOOSE_THEN (mk_var(name,`:(32 address_uarch_event)list`))
        (LABEL_TAC name))] in
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(255 < ctxlen) /\ 77+ctxlen <= 332` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(mld_domain_separation_prefix 12 cl digest) = 77+ctxlen`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`12`;`cl:byte list`;`digest:byte list`]
      LENGTH_MLD_DOMAIN_SEPARATION_PREFIX) THEN
    ASM_REWRITE_TAC[mld_domain_separation_prefix_length;mld_prehash_valid;mld_prehash_length] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  pick "prefix" (SPECL
    [`pc:num`;`sp:int32`;`buf:int32`;`sig:int32`;`ctx:int32`;
     `ctxlen:num`;`pk:int32`;`mf:int32`;`mr:int32`]
    (MATCH_MP (SPECL (`mc:int32`::imports)
      prefix_th) (CONJUNCT1 contracts))) THEN
  pick "core" (SPECL
    [`pc:num`;`buf:int32`;(term `word(pc+vh_core_return):int32`);`pk:int32`;`sig:int32`;
     `word_add buf (word 64):int32`;`word 0:int32`;`word 0:int32`;
     `key:num->byte`;`sg:num->byte`;`[]:byte list`;msg;`0`;`mr:int32`]
    (MATCH_MP (SPECL ([`mc:int32`;`mf:int32`] @ imports)
      core_th) contracts)) THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC tidy THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
    `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;
      `val(mf:int32)`;`val(mr:int32)`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
    ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  REMOVE_THEN "prefix" (MP_TAC o SPECL
    ([`e:(32 address_uarch_event)list`;`cl:byte list`;`digest:byte list`;`ra:int32`] @
     map (fun i -> mk_var("r" ^ string_of_int i,`:int32`)) (0--4))) THEN
  ASM_REWRITE_TAC tidy THEN RISCV_BIGSTEP_TAC exec "s1" THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
  REMOVE_THEN "core" (MP_TAC o SPEC `read events (s1:riscvstate)`) THEN
  ASM_REWRITE_TAC tidy THEN RISCV_BIGSTEP_TAC exec "s2" THEN
  RV32_IMAGE_STEPS_TAC exec [3] THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s3:riscvstate` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC tidy THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
  REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
  (DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC ORELSE
   (FIRST_ASSUM(ASSUME_TAC o MLDSA_SIGNING_TRIM_EMPTY_READS) THEN
    DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC)));;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CORE_CALL  = assuming_proofs (fun () ->
  verify_shake256_core_call verify_shake256_65
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_PREFIX
    MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CORE_CALL  = assuming_proofs (fun () ->
  verify_shake256_core_call verify_shake256_87
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_PREFIX
    MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;
