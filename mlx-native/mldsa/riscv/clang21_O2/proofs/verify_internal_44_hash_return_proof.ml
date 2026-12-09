(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_hash_return_spec.ml";;

let MLDSA_VERIFY44_SQUEEZED_BYTES = prove
 (MLDSA_VERIFY44_SQUEEZED_BYTES_STMT,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`n:num`;`M:num`;`32`] MLDSA_SHAKE256_FIRST_OUTPUT) THEN
  REWRITE_TAC[ARITH_RULE `32<=136`; ARITH_RULE `8*32=256`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int32`;`32`;`num_of_bytelist(list_of_seq (mld_shake256_byte n M) 32)`;
                `j:num`;`s:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
  ASM_SIMP_TAC[MLD_NUM_OF_BYTELIST_LIST_OF_SEQ_DIGIT;WORD_VAL]);;

let MLDSA_VERIFY_INTERNAL_44_HASH_AND_RETURN = prove
 (MLDSA_VERIFY_INTERNAL_44_HASH_AND_RETURN_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let ctx = `word_add sp (word 0x5fb0):int32` and dst = `word_add sp (word 0x5c20):int32` in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  let layout th label = MP_TAC th THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     DISCH_THEN(witness label)] in
  let apply label args n =
    USE_THEN label (fun th -> FIRST_ASSUM(fun initial ->
      if is_eq(concl initial) && lhs(concl initial) = hd args
      then MP_TAC(REWRITE_RULE[initial] (SPECL args th)) else failwith "incoming events")) THEN
    REWRITE_TAC[C_ARGUMENTS;C_RETURN;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALL] THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int n) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    LABEL_TAC "hash" (MATCH_MP (SPEC_ALL MLDSA_VERIFY_INTERNAL_44_HASH_FINALIZE) h) THEN
    LABEL_TAC "decide" (MATCH_MP (SPEC_ALL MLDSA_VERIFY_INTERNAL_44_POST_SQUEEZE_RETURN) h)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REMOVE_THEN "hash" (fun th -> layout (SPECL [`pc:num`;`sp:int32`] th) "hash") THEN
  layout (SPECL [dst;ctx;`pc:num`;`sp:int32`;`word(pc+0xb4c0):int32`] MLDSA_VERIFY_SHAKE256_SQUEEZE32) "squeeze" THEN
  REMOVE_THEN "decide" (fun th -> layout (SPECL [`pc:num`;`sp:int32`;`base:int32`;`ra:int32`] th) "decide") THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  apply "hash" [`read events s0`;`mu:num`;`rows:num`;`cp:int32`;`rb:int32`] 1 THEN
  RV32_IMAGE_STEPS_TAC exec (2--12) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256_squeeze):int32` 13 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s13:riscvstate` THEN
  apply "squeeze" [`read events s13`;`mld_shake256_state 832 (mu+2 EXP 512 * rows)`;
                   `val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`] 14 THEN
  MP_TAC(SPECL [dst;`s14:riscvstate`;`832`;`mu+2 EXP 512 * rows`] MLDSA_VERIFY44_SQUEEZED_BYTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s14:riscvstate` THEN
  let saved i = vsubst [mk_small_numeral(0x7e8-4*i),`k:num`]
                       `read(memory :> bytes32(word_add base (word k))) s14` in
  apply "decide" ([`read events s14`;`c:num->byte`;`mld_shake256_byte 832 (mu+2 EXP 512 * rows)`] @
                  map saved (0--11) @ [`cp:int32`;`rb:int32`]) 15 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_sub sp (word 16):int32 = word_add (word_sub sp (word 320)) (word 304)`]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
