(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_count_spec.ml";;

let MLDSA_HINT_COUNT44_ERROR = prove
 (MLDSA_HINT_COUNT44_ERROR_STMT,
  REWRITE_TAC[mld_unpack_hints_ret;mld_unpack_hints_ok;GSYM NOT_LE] THEN MESON_TAC[]);;

let MLDSA_SIG_UNPACK_HINTS_44_COUNT_REJECT = prove
 (MLDSA_SIG_UNPACK_HINTS_44_COUNT_REJECT_STMT,
  let exec = MLDSA_HINT_COUNT44_EXEC in
  let steps a b = RV32_IMAGE_STEPS_TAC exec (a--b) in
  let branch = RULE_ASSUM_TAC(REWRITE_RULE[word_ult; prove
     (`!v:byte. val(word_zx v:int32) = val v`, SIMP_TAC[VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_32;ARITH])]) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)) THEN
    MLDSA_SIGNING_BRANCH_TAC in
  let run row over =
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES;C_ARGUMENTS;
      C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    SUBGOAL_THEN (vsubst[mk_small_numeral row,`row:num`]
      `mld_unpack_hints_ret 80 4 b row = word 4294967295`) ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA_HINT_COUNT44_ERROR THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[mld_hints_start]) THEN RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    (if row=0 && not over then ASM_MESON_TAC[CONJUNCT1 LT] else
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC (name_of r ^ "_init") r)
      [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
          MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    let snap k = FIRST_ASSUM(fun th ->
      let r = SPEC (mk_small_numeral k) th in
      if can (find_term (fun v -> is_const v && name_of v = "bytes8")) (concl r) then
        ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV r) else failwith "hint count") in
    MAP_EVERY snap (if row=0 then [0] else [row-1;row]) THEN
    steps 1 14 THEN
    (if row=0 then steps 15 15 else steps 15 16) THEN
    let j = if row=0 then 16 else 17 in
    steps j (j+2) THEN branch THEN
    (if over then ALL_TAC else steps (j+3) (j+3) THEN branch) THEN
    let k = if over then j+3 else j+4 in
    steps k (k+9) THEN ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]) in
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THENL map (fun row ->
    MAP_EVERY X_GEN_TAC [`sig:int32`;`pc:num`] THEN WORD_FORALL_OFFSET_TAC 32 THEN
    MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`;`over:bool`] THEN
    REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;WORD_RULE `word_sub (word_add sp (word 32)) (word 32):int32 = sp`] THEN
    STRIP_TAC THEN BOOL_CASES_TAC `over:bool` THENL [run row true;run row false]) (0--3));;
