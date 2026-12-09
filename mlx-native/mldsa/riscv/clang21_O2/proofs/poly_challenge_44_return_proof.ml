(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_return_spec.ml";;

let MLDSA44_CHALLENGE_RETURN = prove
 (MLDSA44_CHALLENGE_RETURN_STMT,
  let exec = MLDSA44_CHALLENGE_EXEC in
  let ctx = `word_add sp (word 16):int32` and buf = `word_add sp (word 224):int32` in
  let imports = [`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let witness name th = X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th)))))
      (LABEL_TAC name o REWRITE_RULE
       [MESON[] `(?es. P es /\ es=a /\ Q es) <=> P a /\ Q a`]) th in
  let norm = map (fun offset ->
     let rule = WORD_RULE (vsubst[mk_small_numeral offset,`offset:num`]
       `word_sub incoming (word offset):int32 = word_add incoming (word_neg(word offset))`) in
     SYM(CONV_RULE(RAND_CONV(RAND_CONV WORD_REDUCE_CONV)) rule))
     (map (fun index -> 4+4*index) (0--9)) in
  let frame_offsets = map (fun index -> WORD_RULE
     (vsubst[mk_small_numeral (4+4*index),`offset:num`;mk_small_numeral(36-4*index),`disp:num`]
      `word_sub incoming (word offset):int32 = word_add (word_sub incoming (word 40)) (word disp)`))
     (0--8) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun ext ->
    witness "release" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL) ext) THEN
    witness "fill" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) ext)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL (`s0:riscvstate`::`pc:num`::imports)
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec [1;2] THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256_release):int32` 3 THEN
  MLDSA_SPONGE_CALL_TAC exec "release" [`read events s`;ctx;`pc:num`;`mc:int32`;`rb:int32`;
    `sp:int32`;`read RA s`] 4 THEN
  MP_TAC(SPECL [`s4:riscvstate`;ctx;`208`] MLDSA_SIGNING_ZERO_BYTES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RV32_IMAGE_STEPS_TAC exec (5--9) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 10 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s10:riscvstate` THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;`pc:num`;buf;
    `word 0:int32`;`word 136:int32`;`read RA s`] 11 THEN
  MP_TAC(SPECL [`s11:riscvstate`;buf;`136`] MLDSA_SIGNING_ZERO_BYTES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RV32_IMAGE_STEPS_TAC exec (12--15) THEN
  MAP_EVERY (fun i ->
   let addr = lhs(concl(el i norm)) in
   let value = if i=0 then `ra:int32` else mk_comb(`saved:num->int32`,mk_small_numeral(i-1)) in
   SUBGOAL_THEN (vsubst[addr,`addr:int32`;value,`value:int32`]
    `read(memory :> bytes32 addr) (s15:riscvstate) = value`) ASSUME_TAC THENL
    [ONCE_REWRITE_TAC[el i norm] THEN
     (if i=0 then ASM_REWRITE_TAC[] else
      FIRST_ASSUM(fun th -> ACCEPT_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
        (SPEC (mk_small_numeral(i-1)) th))));
     ALL_TAC]) (0--9) THEN
  RV32_IMAGE_STEPS_TAC exec (16--27) THEN
  RULE_ASSUM_TAC(REWRITE_RULE norm) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;
    MAP_EVERY SUBST1_TAC frame_offsets THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
