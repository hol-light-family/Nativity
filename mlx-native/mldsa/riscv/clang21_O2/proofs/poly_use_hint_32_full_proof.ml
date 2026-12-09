(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_use_hint_32_full_spec.ml";;

let MLDSA_USE_HINT32_BOUNDS = prove
 (MLDSA_USE_HINT32_BOUNDS_STMT,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[mldsa_use_hint32_rounds;mldsa_use_hint32_events] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND]) THEN
    DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLDSA_USE_HINT32_FULL = prove
 (MLDSA_USE_HINT32_FULL_STMT,
  let exec = RISCV_MK_EXEC_RULE rv32_mldsa_use_hint32_mc in
  EXISTS_TAC `\a h pc ra x y. CONS (EventJump(word(pc+152),ra:int32,T))
    (APPEND (ENUMERATEL 256 (mldsa_use_hint32_rounds a h pc x y))
      [EventJump(word(pc+16),word(pc+44),T)])` THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `256` `pc+44` `pc+152`
    `\i s. read RA s = ra /\ read A0 s = word_add a (word(4*i)) /\
           read A1 s = word_add h (word(4*i)) /\ read A2 s = word_add h (word 1024) /\
           read A3 s = word 4190208 /\ read A4 s = word 4286586879 /\
           (!j. j<256 ==> read(memory :> bytes32(word_add h (word(4*j)))) s = y j) /\
           (!j. i<=j /\ j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\
           (!j. j<i ==> read(memory :> bytes32(word_add a (word(4*j)))) s = mld_poly_use_hint_32 x y j) /\
           read events s = APPEND (ENUMERATEL i (mldsa_use_hint32_rounds a h pc x y))
             (CONS (EventJump(word(pc+16),word(pc+44),T)) e)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES;WORD_ADD_0;LE_0;ARITH_RULE `~(j < 0)`;ENUMERATEL;APPEND] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV);
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 4 (word_add a (word(4*i)):int32) /\
                  aligned 4 (word_add h (word(4*i)):int32)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    SUBGOAL_THEN `nonoverlapping (word_add a (word(4*i)):int32,4) (word pc,156)` ASSUME_TAC THENL
     [NONOVERLAPPING_TAC;ALL_TAC] THEN
    MP_TAC(SPECL [`pc:num`; `word_add a (word(4*i)):int32`; `word_add h (word(4*i)):int32`;
      `word_add h (word 1024):int32`; `(x:num->int32) i`; `(y:num->int32) i`;
      `APPEND (ENUMERATEL i (mldsa_use_hint32_rounds a h pc x y))
        (CONS (EventJump(word(pc+16),word(pc+44),T)) e)`]
      MLDSA_USE_HINT32_ITER) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `s0:riscvstate` THEN STRIP_TAC THEN ASM_SIMP_TAC[LE_REFL];
      SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:riscvstate`;`s1:riscvstate`] THEN
      REPEAT(DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
      REWRITE_TAC[MAYCHANGE;SEQ_ID;GSYM SEQ_ASSOC] THEN
      PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
      CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
      NONSELFMODIFYING_STATE_UPDATE_TAC
        (MATCH_MP aligned_bytes_loaded_update (fst exec)) THEN
      ASSUMPTION_STATE_UPDATE_TAC THEN DISCH_THEN(LABEL_TAC "iteration_write") THEN
      SUBGOAL_THEN
        `(word_add (word_add h (word(4*i))) (word 4) = word_add h (word 1024):int32 <=>
          i+1=256) /\ (i+1<256 <=> ~(i+1=256))` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(SPECL [`i:num`;`h:int32`] MLDSA_RV32_POLY_LOOP_BRANCH) THEN
          ASM_REWRITE_TAC[] THEN
          ASM_SIMP_TAC[ARITH_RULE `i<256 ==> (i+1<256 <=> ~(i+1=256))`] THEN
          CONV_TAC TAUT;
          ASM_ARITH_TAC];
        ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `j<i+1 <=> j<i \/ j=i`;
        TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
        FORALL_AND_THM;FORALL_UNWIND_THM2] THEN
      ASM_SIMP_TAC[mld_poly_use_hint_32; LE_REFL;
        ARITH_RULE `i+1<=j ==> i<=j`; GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
        ARITH_RULE `4*i+4=4*(i+1)`;ENUMERATEL_ADD1;mldsa_use_hint32_rounds;GSYM APPEND_ASSOC] THEN
      CONJ_TAC THENL
       [ASM_CASES_TAC `i+1=256` THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        SUBGOAL_THEN `i<=j` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
        USE_THEN "iteration_write" (SUBST1_TAC o SYM) THEN
        TRANS_TAC EQ_TRANS
          `read(memory :> bytes32(word_add a (word(4*j)))) s0` THEN
        CONJ_TAC THENL [READ_OVER_WRITE_ORTHOGONAL_TAC;ASM_SIMP_TAC[]]]];
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD;GSYM APPEND_ASSOC;APPEND] THEN
    GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN
    REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
    ((DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) ORELSE
     MATCH_MP_TAC MLDSA_USE_HINT32_BOUNDS THEN ARITH_TAC)]);;
