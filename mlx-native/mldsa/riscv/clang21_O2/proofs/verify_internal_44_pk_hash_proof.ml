(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_pk_hash_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_HASH_PK = prove
 (MLDSA_VERIFY_INTERNAL_44_HASH_PK_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let ctx = `word_add sp (word 0x820):int32` and dst = `word_add sp (word 0x4820):int32` in
  let hash = `mld_shake256_state 1312 (num_of_bytelist pubkey)` in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  let jump target n = RV32_JALR_STEP_TAC exec target n in
  let call name args n = MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;VAL_WORD_0] exec name args n in
  let resolved = [`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let imports = `pc:num`::(resolved @ [`sp:int32`;`read RA s`]) in
  let clear_args = [`read events s`;ctx;`pc:num`;`cp:int32`;`rb:int32`;`sp:int32`;`read RA s`] in
  let pos = REWRITE_RULE[ARITH_RULE `1312 MOD 136=88`] (SPEC `1312` MLDSA_SHAKE256_ABSORB_POSITION) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    witness "init" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
    witness "release" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
    witness "fill" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) h)) THEN
  witness "absorb" MLDSA_NATIVE_SHAKE256_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  witness "finalize" MLDSA_NATIVE_SHAKE256_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(SPECL [dst;ctx;`pc:num`;`sp:int32`;`word(pc+0xb248):int32`] MLDSA_SHAKE256_SQUEEZE64) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); DISCH_THEN(witness "squeeze")] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL ([`s0:riscvstate`;`pc:num`] @ resolved)
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  RV32_IMAGE_STEPS_TAC exec (1--6) THEN jump `word(pc + mldsa_shake256_init):int32` 7 THEN call "init" clear_args 8 THEN
  MP_TAC(SPECL [`s8:riscvstate`;ctx] MLDSA_SHAKE_ZERO_CONTEXT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RV32_IMAGE_STEPS_TAC exec (9--13) THEN jump `word(pc + mldsa_shake256_absorb):int32` 14 THEN
  call "absorb" ([`read events s`;ctx;`pk:int32`;`word 0:1600 word`;`0`;`1312`;
                  `num_of_bytelist pubkey`] @ imports) 15 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[pos]) THEN
  RV32_IMAGE_STEPS_TAC exec (16--18) THEN jump `word(pc + mldsa_shake256_finalize):int32` 19 THEN
  call "finalize" ([`read events s`;ctx;`FST(mld_keccak_absorb 136 (word 0) 0 1312 (num_of_bytelist pubkey))`;
                    `88`] @ imports) 20 THEN
  RV32_IMAGE_STEPS_TAC exec (21--30) THEN jump `word(pc + mldsa_shake256_squeeze):int32` 31 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s31:riscvstate` THEN
  USE_THEN "squeeze" (fun th -> FIRST_ASSUM (fun h ->
    if is_eq(concl h) && lhs(concl h) = `read events s31` then
      MP_TAC(REWRITE_RULE[h] (SPECL ([`read events s31`;hash] @ resolved) th))
    else failwith "squeeze event suffix")) THEN
  REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE;mld_shake256_state;pos] THEN
  RISCV_BIGSTEP_TAC exec "s32" THEN
  MP_TAC(SPEC `pubkey:byte list` MLDSA_SIGNING_HASH64) THEN ASM_REWRITE_TAC[mld_shake256_state;pos] THEN DISCH_TAC THEN
  RV32_IMAGE_STEPS_TAC exec (33--35) THEN jump `word(pc + mldsa_shake256_release):int32` 36 THEN call "release" clear_args 37 THEN
  RV32_IMAGE_STEPS_TAC exec (38--42) THEN jump `word(pc + plt_memset):int32` 43 THEN
  MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;`pc:num`;ctx;`word 0:int32`;`word 208:int32`;`read RA s`] 44 THEN
  MP_TAC(SPECL [`s44:riscvstate`;ctx;`208`] MLDSA_SIGNING_ZERO_BYTES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_sub sp (word 0):int32 = word_add (word_sub sp (word 320)) (word 320)`;
    WORD_RULE `word_sub sp (word 16):int32 = word_add (word_sub sp (word 320)) (word 304)`]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_shake256_state;pos] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
