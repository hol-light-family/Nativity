(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_entry_spec.ml";;

let MLDSA_SIG_UNPACK_HINTS_44_CLEAR = prove
 (MLDSA_SIG_UNPACK_HINTS_44_CLEAR_STMT,
  let exec = MLDSA_HINT_COUNT44_EXEC in
  let steps a b = RV32_IMAGE_STEPS_TAC exec (a--b) in
  let zx = prove (`!b:byte. word_zx b:int32 = word(val b)`, REWRITE_TAC[word_zx]) in
  let zero_word = prove
   (`!s:riscvstate h i. read(memory :> bytes(h,1024)) s = 0 /\ i<256
      ==> read(memory :> bytes32(word_add h (word(4*i)))) s = word 0`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    REWRITE_TAC[VAL_WORD_0;BYTES32_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;
      DIMINDEX_32;ARITH_RULE `32 DIV 8=4`] THEN
    MP_TAC(AP_TERM `\n:num. (n DIV 2 EXP (8*(4*i))) MOD 2 EXP (8*4)`
      (ASSUME `read(memory :> bytes(h,1024)) (s:riscvstate)=0`)) THEN
    BETA_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_DIV;READ_BYTES_MOD;DIV_0;MOD_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `i<256 ==> MIN (1024-4*i) 4=4`]) in
  let run row =
    MAP_EVERY X_GEN_TAC [`sig:int32`;`h:int32`;`pc:num`] THEN WORD_FORALL_OFFSET_TAC 32 THEN
    MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    let offsets = map (fun n -> WORD_RULE(vsubst
      [mk_small_numeral n,`n:num`;mk_small_numeral (32-n),`k:num`]
      `word_sub (word_add sp (word 32)) (word n):int32 = word_add sp (word k)`))
      [4;8;12;16;20;24;28;32] in
    REWRITE_TAC(ALL::PAIRWISE::ALLPAIRS::NONOVERLAPPING_CLAUSES::WORD_ADD_0::offsets) THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    MP_TAC (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
      MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `memset_events:num->int32->int32->int32->int32->(32 address_uarch_event)list`
      (LABEL_TAC "memset")) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;C_RETURN;
      MAYCHANGE_REGS_PERMITTED_BY_ABI;mld_hints_start] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
          MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    let snap j = FIRST_ASSUM(fun th ->
      let r = SPEC (mk_small_numeral j) th in
      if can (find_term (fun v -> is_const v && name_of v = "bytes8")) (concl r) then
        ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV r) else failwith "hint count") in
    MAP_EVERY snap (if row=0 then [80] else [79+row;80+row]) THEN
    steps 1 14 THEN (if row=0 then steps 15 15 else steps 15 16) THEN
    let j = if row=0 then 16 else 17 in
    let branch = RULE_ASSUM_TAC(REWRITE_RULE[word_ult;relational2;
        prove (`!v:byte. val(word_zx v:int32) = val v`, SIMP_TAC[VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_32;ARITH])]) THEN
      RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)) THEN MLDSA_SIGNING_BRANCH_TAC in
    steps j (j+2) THEN branch THEN steps (j+3) (j+3) THEN branch THEN steps (j+4) (j+4) THEN
    steps (j+5) (j+7) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` (j+8) THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS
      (mk_var("s" ^ string_of_int(j+8),`:riscvstate`)) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    MLDSA_SIGNING_CALL_TAC exec "memset"
      [`read events s`;`pc:num`;`h:int32`;`word 0:int32`;`word 1024:int32`;`word(pc+0x6d1c):int32`] (j+9) THEN
    let sn = mk_var("s" ^ string_of_int(j+9),`:riscvstate`) in
    SUBGOAL_THEN (vsubst[sn,`s:riscvstate`] `read(memory :> bytes(h,1024)) s = 0`) ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA_SIGNING_ZERO_BYTES THEN ASM_REWRITE_TAC[WORD_ZX_0];ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[zx;APPEND;GSYM APPEND_ASSOC;zero_word] THEN
    REPEAT CONJ_TAC THEN
    (TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
     TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC)) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REPEAT CONJ_TAC THENL map run (0--3));;
