(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_compare_spec.ml";;

let MLDSA_VERIFY_DIFF_ZERO = prove
 (MLDSA_VERIFY_DIFF_ZERO_STMT,
  INDUCT_TAC THEN ASM_REWRITE_TAC[mldsa_verify_diff; WORD_OR_EQ_0; WORD_XOR_EQ_0;
                                 LT; LT_SUC] THEN MESON_TAC[]);;

let MLDSA_VERIFY44_CMP_INBOUNDS = prove
 (MLDSA_VERIFY44_CMP_INBOUNDS_STMT,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[mldsa_verify44_cmp_events] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLDSA_VERIFY44_CMP_BRANCH = prove
 (MLDSA_VERIFY44_CMP_BRANCH_STMT,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
     RISCV_WORD_ADD_LCANCEL_EQ] THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<32 ==> i+1<2 EXP 32`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let MLDSA_VERIFY_INTERNAL_44_CHALLENGE_COMPARE = prove
 (MLDSA_VERIFY_INTERNAL_44_CHALLENGE_COMPARE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add q (word 32):int32 = p` ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th))))) THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  ENSURES_WHILE_UP2_TAC `32` `pc+0xb510` `pc+0xb530`
   `\i s. read S1 s = word_add q (word i) /\ read A2 s = word_add p (word i) /\
          read A3 s = p /\ read A1 s = word_zx(mldsa_verify_diff x y i) /\
          (!j. j<32 ==> read(memory :> bytes8(word_add p (word j))) s = x j) /\
          (!j. j<32 ==> read(memory :> bytes8(word_add q (word j))) s = y j) /\
          read events s = APPEND (ENUMERATEL i (mldsa_verify44_cmp_events p q pc)) e` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC MLDSA_VERIFY_INTERNAL_44_EXEC (1--8) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0;mldsa_verify_diff;WORD_ZX_0;
                                                  ENUMERATEL;APPEND];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `read (memory :> bytes8(word_add p (word i))) s0 = (x:num->byte) i /\
                  read (memory :> bytes8(word_add q (word i))) s0 = (y:num->byte) i`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC MLDSA_VERIFY_INTERNAL_44_EXEC (1--8) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `~(word_add (word_add q (word i)) (word 1):int32 = p) <=> i+1<32`
      (fun th -> REWRITE_TAC[th]) THENL [MP_TAC(SPECL [`i:num`;`q:int32`] MLDSA_VERIFY44_CMP_BRANCH) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM WORD_ZX_XOR;GSYM WORD_ZX_OR;
                GSYM ADD1;mldsa_verify_diff;ENUMERATEL;mldsa_verify44_cmp_events;GSYM APPEND_ASSOC;APPEND] THEN
    REWRITE_TAC[ADD1] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC (ISPEC `read A0 s0:int32` (MESON[] `!v:A. ?u. v=u`)) THEN
    DISCH_THEN(X_CHOOSE_TAC `u:int32`) THEN
    RV32_IMAGE_STEPS_TAC MLDSA_VERIFY_INTERNAL_44_EXEC (1--11) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM MLDSA_VERIFY_DIFF_ZERO] THEN
    CONJ_TAC THENL
     [SPEC_TAC(`mldsa_verify_diff x y 32`,`v:byte`) THEN
      SPEC_TAC(`u:int32`,`u:int32`) THEN
      REWRITE_TAC[ARITH_RULE `n<1 <=> n=0`; VAL_EQ_0] THEN BITBLAST_TAC;
      MATCH_MP_TAC MLDSA_VERIFY44_CMP_INBOUNDS THEN ARITH_TAC]]);;
