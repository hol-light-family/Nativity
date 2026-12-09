(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_digest_call_spec.ml";;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_CALL = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_CALL_STMT,
  let exec = MLDSA_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_PROLOGUE_EXEC in
  let pc = `pc:num` and imports = [`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`] in
  let addr off = if off = 0 then `bottom:int32` else
    vsubst[mk_small_numeral off,`off:num`] `word_add bottom (word off):int32` in
  let subtract off n = WORD_RULE(vsubst
    [addr off,`sp:int32`;mk_small_numeral n,`n:num`;addr(off-n),`p:int32`]
    `word_sub sp (word n):int32 = p`) in
  let slots = map (subtract 1024) [448;4;8;12;16;20;24] in
  let saved = map (fun i -> mk_var("old_s" ^ string_of_int i,`:int32`)) (0--4) in
  let layout rules =
    ASM_REWRITE_TAC (rules @ [ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;ARITH]) THEN
    REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  let run off =
    let localsp = addr off in
    let rules = subtract off 560 :: slots in
    RULE_ASSUM_TAC(REWRITE_RULE rules) THEN ASM_REWRITE_TAC rules THEN
    let code = rhs(concl(REWRITE_CONV[fst exec]
      `(word(pc + load1):int32,LENGTH rv32im_mldsa_multilevel_O2_load1)`)) in
    MAP_EVERY (fun (a,n) ->
      SUBGOAL_THEN (list_mk_icomb "nonoverlapping" [mk_pair(a,mk_small_numeral n);code])
        ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC])
      [addr 576,448;localsp,64;addr(off-560),560] THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `list_of_seq (mld_shake256_byte mlen (num_of_bytelist m)) 64 = mldsa_h m 64`
     ASSUME_TAC THENL
     [MP_TAC(SPEC `m:byte list` MLDSA_SIGNING_SHAKE256_BYTES) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL ([`s0:riscvstate`;pc] @ imports)
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    MP_TAC(SPECL [pc;addr 1024;`ra:int32`;`sig:int32`;`ctx:int32`;`ctxlen:num`;
                  `msg:int32`;`mlen:num`;`pk:int32`;`mc:int32`;`mf:int32`;`mr:int32`]
      MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_PROLOGUE) THEN
    ANTS_TAC THENL [layout rules;DISCH_THEN(MP_TAC o SPECL (`e:(32 address_uarch_event)list`::saved))] THEN
    ASM_REWRITE_TAC (rules @ [C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    RISCV_BIGSTEP_TAC exec "s1" THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    USE_THEN "hash" (MP_TAC o SPECL
      [`read events (s1:riscvstate)`;localsp;`64`;`msg:int32`;`mlen:num`;`num_of_bytelist m`;
       pc;hd imports;last imports;localsp;`word(pc+0xbb1c):int32`]) THEN
    ANTS_TAC THENL [layout rules;ALL_TAC] THEN
    ASM_REWRITE_TAC (rules @ [C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;
      MESON[] `(?d. P d /\ d = f /\ Q d) <=> P f /\ Q f`]) THEN
    RISCV_BIGSTEP_TAC exec "s2" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let hash = MATCH_MP (SPEC_ALL MLDSA_SHAKE256_SHORT_OUTPUT_IMAGE_FULL) th in
    X_CHOOSE_THEN (mk_var("trace",type_of(fst(dest_exists(concl hash))))) (LABEL_TAC "hash") hash) THEN
  X_GEN_TAC pc THEN WORD_FORALL_OFFSET_TAC 1024 THEN X_GEN_TAC `bottom:int32` THEN REPEAT GEN_TAC THEN
  REWRITE_TAC (slots @ [LET_DEF;LET_END_DEF;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]) THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (bottom:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  MP_TAC(SPEC (addr 224) MLDSA_UNIFORM_LOCAL_SP) THEN ANTS_TAC THENL
   [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(DISJ_CASES_THEN(fun eq -> RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN ASSUME_TAC eq)) THENL
   [run 576;run 560]);;
