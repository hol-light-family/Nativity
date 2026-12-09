(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_vec_65_spec.ml";;

let MLDSA_NATIVE_POLYVECL_UNIFORM_GAMMA1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLYVECL_UNIFORM_GAMMA1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  let exec=MLDSA_SIGNING_EXEC "sign_gamma1_vec_65"
    (layout_range "mldsa65_polyvecl_uniform_gamma1") in
  let stack=[WORD_RULE `word_sub (word_add base (word 4480)) (word 4480):int32 = base`;
             WORD_RULE `word_sub (word_add base (word 4448)) (word 4448):int32 = base`;
             WORD_RULE `word_sub (word_add base (word 4480)) (word 1360):int32=word_add base (word 3120)`] in
  let lanes=DEPTH_CONV(fun t -> if is_forall t && rand(lhand(snd(dest_forall t)))=`4`
                         then EXPAND_CASES_CONV t else failwith "not a lane quantifier") in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES;MULT_CLAUSES] in
  let norm th = CONV_RULE (DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE(stack@ar@[LET_DEF;LET_END_DEF]) (CONV_RULE (lanes THENC DEPTH_CONV BETA_CONV) th)) in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    LABEL_TAC "x4" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
    LABEL_TAC "scalar" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h)) THEN
  MAP_EVERY X_GEN_TAC [`d:int32`;`src:int32`;`pc:num`] THEN WORD_FORALL_OFFSET_TAC 4480 THEN
  MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN REWRITE_TAC(stack@[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]) THEN STRIP_TAC THEN
  let choose label th = MP_TAC(norm th) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PAIRWISE;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES;WORD_ADD_0] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      DISCH_THEN(X_CHOOSE_THEN (mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label))] in
  REMOVE_THEN "x4" (choose "first" o SPECL [`\j. word_add d (word(1024*j)):int32`;`src:int32`;`pc:num`;
    `word_add base (word 4448):int32`;`word(pc+0xd470):int32`]) THEN
  REMOVE_THEN "scalar" (choose "last" o SPECL [`word_add d (word 4096):int32`;`src:int32`;`pc:num`;
    `word_add base (word 4480):int32`;`ra:int32`]) THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC ~imports [`S0`;`S1`;`S2`;`S3`] THEN RV32_IMAGE_STEPS_TAC exec (1--26) THEN
  RV32_JALR_STEP_TAC exec `word(pc + mldsa65_poly_uniform_gamma1_4x):int32` 27 THEN
  SUBGOAL_THEN `word_zx(word kappa:int16):int32=word kappa` ASSUME_TAC THENL
   [ASM_SIMP_TAC[word_zx;VAL_WORD;DIMINDEX_16;ARITH_RULE `2 EXP 16=65536`;MOD_LT];ALL_TAC] THEN
  let sample label i nonces =
    let st=mk_var("s"^string_of_int i,`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS st THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD;MLDSA_SIGNING_NONCE_LOW16]) THEN
    REMOVE_THEN label (MP_TAC o norm o SPECL [mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,st);
      `seed:num`;nonces;`rb:int32`]) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;ADD_CLAUSES;WORD_ADD_0] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int(i+1)) in
  sample "first" 27 `\j:num. word(kappa+j):int16` THEN
  RV32_IMAGE_STEPS_TAC exec (29--40) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa65_poly_uniform_gamma1):int32` 41 THEN
  sample "last" 41 `word(kappa+4):int16` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) (SPEC `5` POLYVEC_JOIN)) THEN
    REWRITE_TAC[mld_sign_y;mld_polyvec] THEN
    SIMP_TAC[DIV_MULT_ADD;MOD_MULT_ADD;ARITH_RULE `~(256=0)`;ARITH_RULE `i<256 ==> i DIV 256=0`;MOD_LT;ADD_CLAUSES] THEN
    CONV_TAC EXPAND_CASES_CONV THEN RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES]) THEN
    REWRITE_TAC[LEFT_ADD_DISTRIB] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[WORD_ADD_0;ADD_CLAUSES];
    MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
