(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_spec.ml";;

let MLDSA_NATIVE_SIG_UNPACK_HINTS_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_SIG_UNPACK_HINTS_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  let exec = MLDSA_HINT_COUNT44_EXEC in
  let lo = `mld_hints_start 80 (b:num->byte) row`
  and stop = `val((b:num->byte)(80+row))` in
  let ordered = vsubst[lo,`lo:num`;stop,`stop:num`]
    `!j. lo<j /\ j<stop ==> val((b:num->byte)(j-1))<val(b j)` in
  let fit = ASM_REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC in
  let choose name th =
    MP_TAC th THEN ANTS_TAC THENL [fit;ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN (mk_var(name,`:(32 address_uarch_event)list`)) (LABEL_TAC name)) in
  let fst_args = [`sig:int32`;`h:int32`;`pc:num`] in
  let apply name args n =
    REMOVE_THEN name (MP_TAC o SPECL args) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF] THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int n) in
  let indices =
    SUBGOAL_THEN `!i. i<80 ==> read(memory :> bytes8(word_add sig (word(2336+i)))) s0 = (b:num->byte) i`
      ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `i<80 ==> i<84`];ALL_TAC] THEN
    SUBGOAL_THEN `!i. i<80 ==> read(memory :> bytes8(word_add (word_add sig (word 2336)) (word i))) s0 =
                             (b:num->byte) i`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD];ALL_TAC] in
  let restore_slots = map (fun n -> WORD_RULE(vsubst
    [mk_small_numeral n,`n:num`;mk_small_numeral (32-n),`k:num`]
    `word_sub sp (word n):int32 = word_add (word_sub sp (word 32)) (word k)`))
    [4;8;12;16;20;24;28] in
  let output status =
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;GSYM WORD_ADD;GSYM WORD_ADD_ASSOC;status;
      WORD_RULE `word_add (word_sub sp (word 32)) (word 32):int32 = sp`] THEN
    CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REPEAT CONJ_TAC THEN
    TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
    TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) THEN
    TRY(DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[mld_unpack_hints] THEN NO_TAC) THEN
    TRY(COND_CASES_TAC THEN ASM_SIMP_TAC[mld_unpack_hints] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) in
  let code_loaded =
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS in
  let good_counts = mk_conj
    (mk_binop `(<=):num->num->bool` lo stop,mk_binop `(<=):num->num->bool` stop `80`) in
  let bad_counts = mk_disj
    (mk_binop `(<):num->num->bool` `80` stop,mk_binop `(<):num->num->bool` stop lo) in
  let reject =
   SUBGOAL_THEN bad_counts ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    let reject = `mld_unpack_hints_ret 80 4 (b:num->byte) row = word 4294967295` in
    SUBGOAL_THEN reject ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA_HINT_COUNT44_ERROR THEN ASM_REWRITE_TAC[] THEN NO_TAC;ALL_TAC] THEN
    let over = mk_binop `(<):num->num->bool` `80` stop in
    let spec = UNDISCH(SPEC `row:num` MLDSA_SIG_UNPACK_HINTS_44_COUNT_REJECT) in
    choose "reject" (SPECL [`sig:int32`;`pc:num`;`sp:int32`;`ra:int32`;over] spec) THEN
    EXISTS_TAC `reject:(32 address_uarch_event)list` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN ENSURES_INIT_TAC "s0" THEN code_loaded THEN
    SUBGOAL_THEN `!i. i<4 ==> read(memory :> bytes8(word_add sig (word(2416+i)))) s0 = (b:num->byte)(80+i)`
      ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `2416+i=2336+(80+i)`] THEN ASM_SIMP_TAC[ARITH_RULE `i<4 ==> 80+i<84`];ALL_TAC] THEN
    REMOVE_THEN "reject" (MP_TAC o SPECL [`e:(32 address_uarch_event)list`;`h:int32`;`b:num->byte`;
      `mc:num`;`val(mf:int32)`;`mr:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
    output (ASSUME reject) in
  let accept =
  let clear = MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
    MLDSA_SIG_UNPACK_HINTS_44_CLEAR) (ASSUME `memset_full_contract mf ea el ev`) in
  choose "clear" (SPECL (fst_args @ [`sp:int32`;`ra:int32`])
    (UNDISCH(SPEC `row:num` clear))) THEN
  choose "scan" (SPECL (fst_args @ [lo;stop;`b:num->byte`]) MLDSA_SIG_UNPACK_HINTS_44_INDEX_RESULT) THEN
  choose "padding" (SPECL [`sig:int32`;`pc:num`;`row:num`;stop;`b:num->byte`]
    MLDSA_SIG_UNPACK_HINTS_44_PADDING_RESULT) THEN
  ASM_CASES_TAC ordered THEN
  (META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC (name_of r ^ "_init") r) [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] THEN
  ENSURES_INIT_TAC "s0" THEN indices THEN
  code_loaded THEN
  apply "clear" ([`e:(32 address_uarch_event)list`;`b:num->byte`;`mc:num`;`mr:num`] @
    map (fun r -> list_mk_icomb "read" [r;`s0:riscvstate`]) [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`]) 1 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[word_zx]) THEN apply "scan" [`read events s1`] 2 THEN
  SUBGOAL_THEN
    `mld_unpack_hints_ret 80 4 (b:num->byte) row =
       (if (!j. mld_hints_start 80 b row<j /\ j<val(b(80+row)) ==> val(b(j-1))<val(b j))
        then if row=3 /\ ~(!j. val(b(80+row))<=j /\ j<80 ==> b j=word 0)
             then word 4294967295 else word 0
        else word 4294967295)` (LABEL_TAC "model_status") THENL
   [REWRITE_TAC[mld_unpack_hints_ret;mld_unpack_hints_ok;ARITH_RULE `4-1=3`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(fun (asl,_) ->
    let load = RULE_ASSUM_TAC(REWRITE_RULE restore_slots) in
    if exists(fun (_,th) -> concl th = ordered) asl then
      apply "padding" [`read events s2`] 3 THEN load THEN RV32_IMAGE_STEPS_TAC exec (4--12)
    else load THEN RV32_IMAGE_STEPS_TAC exec (3--12)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RISCV_JALR_ALIGNED_MASK_WORD]) THEN
  REMOVE_THEN "model_status" (fun ret -> output ret)) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ASM_CASES_TAC good_counts THENL
   [UNDISCH_TAC good_counts THEN STRIP_TAC THEN accept;
    reject]);;
