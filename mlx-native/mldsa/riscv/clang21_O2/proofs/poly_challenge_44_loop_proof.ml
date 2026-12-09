(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_loop_spec.ml";;

let MLDSA44_CHALLENGE_STREAM_ITERATION = prove
 (MLDSA44_CHALLENGE_STREAM_ITERATION_STMT,
  let stream = `mld_shake256_byte 32 challenge`
  and n = `tested:num` in
  let simp = [mldsa_rv32_challenge44_invariant;LET_DEF;LET_END_DEF;KECCAK_READ_STATE;
              mldsa_rv32_challenge44_frame;MAYCHANGE_REGS_PERMITTED_BY_ABI] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN
  STRIP_TAC THEN
  let termination = REWRITE_RULE[mld_poly_challenge_terminates]
    (ASSUME `mld_poly_challenge_terminates 39 32 challenge`) in
  ABBREV_TAC `count = FST(mld_poly_challenge_step 39 (mld_shake256_byte 32 challenge) tested)` THEN
  ABBREV_TAC `coeffs = SND(mld_poly_challenge_step 39 (mld_shake256_byte 32 challenge) tested)` THEN
  ABBREV_TAC `byte = mld_shake256_byte 32 challenge (8+tested)` THEN
  ABBREV_TAC `pos = (7+tested) MOD 136+1` THEN
  ABBREV_TAC `block = (7+tested) DIV 136` THEN
  ABBREV_TAC `sponge = mldsa_rv32_challenge44_state challenge block` THEN
  ABBREV_TAC `signs = word_ushr (mld_poly_challenge_signs(mld_shake256_byte 32 challenge)) count` THEN
  MP_TAC(SPEC n (CONJUNCT2(MATCH_MP (SPECL [`39`;stream] MLD_POLY_CHALLENGE_BYTES) termination))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `count<39` ASSUME_TAC THENL [EXPAND_TAC "count" THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`39`;stream;n] MLD_POLY_CHALLENGE_BYTES_NEXT) THEN
  ASM_REWRITE_TAC[termination;mld_poly_challenge_accept;ARITH_RULE `256-39=217`] THEN
  DISCH_THEN(LABEL_TAC "end") THEN
  MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] (SPEC `7+tested` MLDSA44_CHALLENGE_CURSOR)) THEN
  REWRITE_TAC[ARITH_RULE `(7+n)+1=7+(n+1)`;ARITH_RULE `7+(n+1)=8+n`;
              ASSUME `(7+tested) MOD 136+1=pos`;ASSUME `(7+tested) DIV 136=block`] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(SPECL [`pc:num`;`sp:int32`;`poly:int32`;`pos:num`;`217+count`;`byte:byte`]
    MLDSA44_CHALLENGE_ITERATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `step_events:(32 address_uarch_event)list` (LABEL_TAC "iter")) THEN
  EXISTS_TAC `step_events:(32 address_uarch_event)list` THEN
  REPEAT GEN_TAC THEN REWRITE_TAC(simp @ [mldsa_rv32_challenge44_frame;MAYCHANGE_REGS_PERMITTED_BY_ABI;
    ARITH_RULE `7+(n+1)=8+n`]) THEN
  ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`rb:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  ABBREV_TAC `lo = read S5 (s0:riscvstate)` THEN ABBREV_TAC `hi = read S4 (s0:riscvstate)` THEN
  SUBGOAL_THEN `bit 0 (lo:int32) <=> bit 0 (signs:int64)` ASSUME_TAC THENL
   [SUBGOAL_THEN `word_join (hi:int32) (lo:int32):int64 = signs` (SUBST1_TAC o SYM) THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[BIT_WORD_JOIN;DIMINDEX_32;DIMINDEX_64;ARITH]];
    ALL_TAC] THEN
  SUBGOAL_THEN `bit 0 (lo:int32) <=>
                bit count (mld_poly_challenge_signs(mld_shake256_byte 32 challenge))` ASSUME_TAC THENL
   [UNDISCH_TAC `bit 0 (lo:int32) <=> bit 0 (signs:int64)` THEN
    ONCE_REWRITE_TAC[SYM(ASSUME
      `word_ushr (mld_poly_challenge_signs(mld_shake256_byte 32 challenge)) count = signs`)] THEN
    REWRITE_TAC[BIT_WORD_USHR;DIMINDEX_64;ADD_CLAUSES;ARITH];ALL_TAC] THEN
  REMOVE_THEN "iter" (MP_TAC o REWRITE_RULE simp o SPECL
    [`e:(32 address_uarch_event)list`;`sponge:1600 word`;`val(sponge:1600 word) MOD 2 EXP 1088`;
     `lo:int32`;`hi:int32`;`coeffs:num->int32`;`mc:num`;`mf:num`;`rb:num`]) THEN
  ANTS_TAC THENL
   [ASM_CASES_TAC `pos=136` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `keccak_f1600 sponge = mldsa_rv32_challenge44_state challenge (block+1)` SUBST1_TAC THENL
       [EXPAND_TAC "sponge" THEN REWRITE_TAC[MLDSA44_CHALLENGE_ADVANCE_BLOCK];ALL_TAC];
      EXPAND_TAC "sponge"] THEN
    EXPAND_TAC "byte" THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th)=`8+tested`
       then GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [SYM th] else NO_TAC) THEN
    ASM_SIMP_TAC[MLDSA44_CHALLENGE_BLOCK_BYTE];
    ALL_TAC] THEN
  RISCV_BIGSTEP_TAC MLDSA44_CHALLENGE_EXEC "s1" THEN ENSURES_FINAL_STATE_TAC THEN
  MP_TAC(SPECL[`39`;stream;n] MLD_POLY_CHALLENGE_STEP_ADD1) THEN
  ASM_REWRITE_TAC[mld_poly_challenge_accept;ARITH_RULE `256-39=217`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th;FST;SND]) THEN
  USE_THEN "end" (fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `pos=136` THEN ASM_CASES_TAC `val(byte:byte)<=217+count` THEN
  (ASM_REWRITE_TAC[FST;SND;ADD_ASSOC;WORD_USHR_COMPOSE;BETA_THM;
     ARITH_RULE `(217+k)+1=256 <=> k+1=39`] THEN
   TRY (ASM_CASES_TAC `count+1=39` THEN ASM_REWRITE_TAC[ARITH_RULE `count+1=39 ==> 217+count+1=256`]) THEN
   ASM_REWRITE_TAC[MLDSA44_CHALLENGE_ADVANCE_BLOCK] THEN
   TRY (EXPAND_TAC "sponge" THEN ASM_REWRITE_TAC[MLDSA44_CHALLENGE_ADVANCE_BLOCK]) THEN
   ASM_SIMP_TAC[mld_poly_challenge_sign;GSYM ADD_ASSOC] THEN
   SUBST1_TAC (SYM(ASSUME
      `word_ushr (mld_poly_challenge_signs(mld_shake256_byte 32 challenge)) count = signs`)) THEN
   REWRITE_TAC[BIT_WORD_USHR;DIMINDEX_64;ADD_CLAUSES;ARITH;WORD_USHR_COMPOSE] THEN
   ASM_REWRITE_TAC[]));;

let MLDSA44_CHALLENGE_LOOP = prove
 (MLDSA44_CHALLENGE_LOOP_STMT,
  let step = SPECL [`pc:num`;`sp:int32`;`poly:int32`;`challenge:num`;`i:num`]
    MLDSA44_CHALLENGE_STREAM_ITERATION in
  let count = `mld_poly_challenge_bytes 39 (mld_shake256_byte 32 challenge)` in
  let ih = mk_forall(`i:num`,mk_imp(vsubst[count,`count:num`] `i<count`,snd(dest_imp(concl step)))) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN ih (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM;SKOLEM_THM]) THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC step THEN
    ASM_REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `history:num->(32 address_uarch_event)list` (LABEL_TAC "steps")) THEN
  EXISTS_TAC (list_mk_icomb "ENUMERATEL" [count;`history:num->(32 address_uarch_event)list`]) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[mldsa_rv32_challenge44_frame;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_UP2_TAC count `pc+0x8a68` `pc+0x8ac8`
   `\i s. mldsa_rv32_challenge44_invariant sp poly challenge i s /\
          read events s = APPEND (ENUMERATEL i history) e /\
          mldsa_rv32_challenge44_bounds pc sp poly (ENUMERATEL i history)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLD_POLY_CHALLENGE_BYTES_POS THEN
    ASM_REWRITE_TAC[GSYM mld_poly_challenge_terminates;ARITH_RULE `~(39=0)`];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ENUMERATEL;APPEND;mldsa_rv32_challenge44_bounds;memaccess_inbounds_def;ALL];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`rb:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    USE_THEN "steps" (fun steps ->
      let run = SPEC `i:num` steps in
      let run = MP run (ASSUME (fst(dest_imp(concl run)))) in
      MP_TAC(REWRITE_RULE[mldsa_rv32_challenge44_frame;MAYCHANGE_REGS_PERMITTED_BY_ABI] (SPECL
        [`APPEND (ENUMERATEL i history) e:(32 address_uarch_event)list`;`mc:num`;`mf:num`;`rb:num`] run))) THEN
    RISCV_BIGSTEP_TAC MLDSA44_CHALLENGE_EXEC "s1" THEN ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[mldsa_rv32_challenge44_bounds]) THEN
    ASM_REWRITE_TAC[ENUMERATEL_ADD1;GSYM APPEND_ASSOC;mldsa_rv32_challenge44_bounds;MEMACCESS_INBOUNDS_APPEND];
    REWRITE_TAC[mldsa_rv32_challenge44_invariant;LET_DEF;LET_END_DEF;mld_poly_challenge] THEN
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
