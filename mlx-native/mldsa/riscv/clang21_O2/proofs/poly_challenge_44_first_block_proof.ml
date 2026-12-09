(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_first_block_spec.ml";;

let MLDSA44_CHALLENGE_FIRST_BLOCK = prove
 (MLDSA44_CHALLENGE_FIRST_BLOCK_STMT,
  let exec = MLDSA44_CHALLENGE_EXEC in
  let ctx = `word_add sp (word 16):int32` and buf = `word_add sp (word 224):int32` in
  let imports = [`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let ctxpos = WORD_RULE `word_add (word_add sp (word 16)) (word 200):int32 = word_add sp (word 216)` in
  let sponge = `FST(mld_keccak_absorb 136 (word 0) 0 32 challenge)` in
  let jump va n = RV32_JALR_STEP_TAC exec
    (vsubst[mk_small_numeral va,`va:num`] `word(pc+va):int32`) n in
  let witness name th =
    X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th)))))
      (LABEL_TAC name o REWRITE_RULE
        [WORD_SUB_0;MESON[] `(?es. P es /\ es=a /\ Q es) <=> P a /\ Q a`]) th in
  let call = MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;ctxpos] exec in
  let output = REWRITE_RULE[ARITH_RULE `8*136=1088`]
   (MP (SPECL [`32`;`challenge:num`;`136`] MLDSA_SHAKE256_FIRST_OUTPUT)
       (ARITH_RULE `136<=136`)) in
  REPEAT GEN_TAC THEN DISCH_THEN
    (witness "init" o MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL)) THEN
  witness "absorb" MLDSA_NATIVE_SHAKE256_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  witness "finalize" MLDSA_NATIVE_SHAKE256_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(SPECL [buf;ctx;`pc:num`;`sp:int32`;`word(pc+0x8a28):int32`] MLDSA_SHAKE256_SQUEEZE136) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); DISCH_THEN(witness "block")] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL (`s0:riscvstate`::`pc:num`::imports)
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec [1;2] THEN jump (layout "mldsa_shake256_init") 3 THEN
  call "init" [`read events s`;ctx;`pc:num`;`mc:int32`;`rb:int32`;`sp:int32`;`read RA s`] 4 THEN
  MP_TAC(SPECL [`s4:riscvstate`;ctx] MLDSA_SHAKE_ZERO_CONTEXT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ctxpos]) THEN
  RV32_IMAGE_STEPS_TAC exec (5--8) THEN jump (layout "mldsa_shake256_absorb") 9 THEN
  call "absorb" ([`read events s`;ctx;`seed:int32`;`word 0:1600 word`;`0`;`32`;`challenge:num`;`pc:num`] @
    imports @ [`sp:int32`;`read RA s`]) 10 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MLDSA_SHAKE256_ABSORB_POSITION;ARITH_RULE `32 MOD 136 = 32`]) THEN
  RV32_IMAGE_STEPS_TAC exec [11;12] THEN jump (layout "mldsa_shake256_finalize") 13 THEN
  call "finalize" ([`read events s`;ctx;sponge;`32`;`pc:num`] @ imports @ [`sp:int32`;`read RA s`]) 14 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONV_RULE(DEPTH_CONV NUM_RED_CONV) (SPEC `32` MLD_CHALLENGE_STATE)]) THEN
  RV32_IMAGE_STEPS_TAC exec (15--20) THEN jump (layout "mldsa_shake256_squeeze") 21 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s21:riscvstate` THEN
  FIRST_ASSUM(fun th ->
    let old = `read events (s21:riscvstate)` in
    if not(is_eq(concl th) && fst(dest_eq(concl th))=old) then failwith "events";
    REMOVE_THEN "block" (MP_TAC o REWRITE_RULE[th;ctxpos] o SPECL
      ([old;`mld_shake256_state 32 challenge`] @ imports))) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE] THEN
  RISCV_BIGSTEP_TAC exec "s22" THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[output] THEN
  REPEAT CONJ_TAC THEN
  (MLDSA_SIGNING_TRACE_TAC ORELSE DISCHARGE_MEMACCESS_INBOUNDS_TAC));;
