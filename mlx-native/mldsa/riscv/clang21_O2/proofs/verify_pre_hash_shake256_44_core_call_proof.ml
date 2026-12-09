(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_core_call_spec.ml";;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CORE_CALL = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CORE_CALL_STMT,
  let exec = MLDSA_SIGNING_EXEC "verify_pre_hash_shake256_44_core_call" (0xbba8,0xbbac) in
  let contracts = ASSUME
    `memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev` in
  let imports = [`ea:int32`;`el:num`;`ev:num`] in
  let msg = `mld_domain_separation_prefix 12 cl digest` in
  let tidy = [C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;
              rv32_verify_shake256_44_spills;LENGTH;CONJUNCT1 num_of_bytelist;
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
      MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_PREFIX) (CONJUNCT1 contracts))) THEN
  pick "core" (SPECL
    [`pc:num`;`buf:int32`;`word(pc+0xbba8):int32`;`pk:int32`;`sig:int32`;
     `word_add buf (word 64):int32`;`word 0:int32`;`word 0:int32`;
     `key:num->byte`;`sg:num->byte`;`[]:byte list`;msg;`0`;`mr:int32`]
    (MATCH_MP (SPECL ([`mc:int32`;`mf:int32`] @ imports)
      MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT) contracts)) THEN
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
