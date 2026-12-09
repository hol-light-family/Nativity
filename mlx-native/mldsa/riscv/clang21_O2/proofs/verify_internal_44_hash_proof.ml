(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_hash_spec.ml";;

let MLDSA_VERIFY44_ABSORB_ROWS = prove
 (MLDSA_VERIFY44_ABSORB_ROWS_STMT,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`64`;`768`;`mu:num`;`rows:num`] MLD_SHAKE256_ABSORB_APPEND) THEN
  REWRITE_TAC[ARITH_RULE `8*64=512`;ARITH_RULE `64 MOD 136=64`;ARITH_RULE `64+768=832`]);;

let MLDSA_VERIFY_INTERNAL_44_HASH_FINALIZE = prove
 (MLDSA_VERIFY_INTERNAL_44_HASH_FINALIZE_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC and ctx = `word_add sp (word 0x5fb0):int32` in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  let jump target n = RV32_JALR_STEP_TAC exec target n in
  let call name args n = MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;VAL_WORD_0] exec name args n in
  let imports = [`pc:num`;`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`;`sp:int32`;`read RA s`] in
  let A = `FST(mld_keccak_absorb 136 (word 0) 0 64 mu)` and
      B = `FST(mld_keccak_absorb 136 (word 0) 0 832 (mu+2 EXP 512 * rows))` in
  let pos = REWRITE_RULE[ARITH_RULE `64 MOD 136=64`] (SPEC `64` MLDSA_SHAKE256_ABSORB_POSITION)
  and last = REWRITE_RULE[ARITH_RULE `832 MOD 136=16`] (SPEC `832` MLDSA_SHAKE256_ABSORB_POSITION) in
  REPEAT GEN_TAC THEN DISCH_THEN(witness "init" o MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL)) THEN
  witness "absorb" MLDSA_NATIVE_SHAKE256_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  witness "finalize" MLDSA_NATIVE_SHAKE256_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `mu < 2 EXP 512` (fun h -> LABEL_TAC "append" (MATCH_MP (SPECL [`mu:num`;`rows:num`] MLDSA_VERIFY44_ABSORB_ROWS) h)) THENL
   [MP_TAC(ISPECL [`word_add sp (word 0x5c60):int32`;`64`;`read memory (s0:riscvstate)`] READ_BYTES_BOUND) THEN
    ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;ARITH_RULE `8*64=512`]; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 4 (word_add sp (word 0x5fb0):int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--7) THEN jump `word(pc + mldsa_shake256_init):int32` 8 THEN
  call "init" [`read events s`;ctx;`pc:num`;`cp:int32`;`rb:int32`;`sp:int32`;`read RA s`] 9 THEN
  MP_TAC(SPECL [`s9:riscvstate`;ctx] MLDSA_SHAKE_ZERO_CONTEXT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RV32_IMAGE_STEPS_TAC exec (10--17) THEN jump `word(pc + mldsa_shake256_absorb):int32` 18 THEN
  call "absorb" ([`read events s`;ctx;`word_add sp (word 0x5c60):int32`;`word 0:1600 word`;
                  `0`;`64`;`mu:num`] @ imports) 19 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[pos]) THEN
  RV32_IMAGE_STEPS_TAC exec (20--27) THEN jump `word(pc + mldsa_shake256_absorb):int32` 28 THEN
  call "absorb" ([`read events s`;ctx;`word_add sp (word 0x5ca0):int32`;A;`64`;`768`;`rows:num`] @ imports) 29 THEN
  USE_THEN "append" (fun h -> RULE_ASSUM_TAC(REWRITE_RULE[h;last])) THEN
  RV32_IMAGE_STEPS_TAC exec (30--33) THEN jump `word(pc + mldsa_shake256_finalize):int32` 34 THEN
  call "finalize" ([`read events s`;ctx;B;`16`] @ imports) 35 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_sub sp (word 0):int32 = word_add (word_sub sp (word 320)) (word 320)`;
    WORD_RULE `word_sub sp (word 16):int32 = word_add (word_sub sp (word 320)) (word 304)`]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_shake256_state;last] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
