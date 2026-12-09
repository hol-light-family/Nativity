(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/invntt_scale_spec.ml";;

let RV32_MLD_INVNTT_SCALE_INBOUNDS = prove
 (RV32_MLD_INVNTT_SCALE_INBOUNDS_STMT,
  INDUCT_TAC THENL
   [REWRITE_TAC[ENUMERATEL; memaccess_inbounds_def; ALL];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ENUMERATEL; MEMACCESS_INBOUNDS_APPEND] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[rv32_mld_invntt_scale_events] THEN
      DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

let RV32_MLD_INVNTT_SCALE = prove
 (RV32_MLD_INVNTT_SCALE_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS; NONOVERLAPPING_CLAUSES] THEN
  STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `256` `pc+0x70e4` `pc+0x712c`
   `\i s. read A0 s = word_add a (word(4 * i)) /\
          read A4 s = word_add a (word 1024) /\ read A1 s = word 4294967295 /\
          read A3 s = word 58728449 /\ read A5 s = word 41978 /\ read A2 s = word 4286586879 /\
          (!j. j < i ==> read (memory :> bytes32 (word_add a (word(4*j)))) s = mld_fqscale (x j)) /\
          (!j. i <= j /\ j < 256 ==> read (memory :> bytes32
                 (word_add a (word(4 * j)))) s = x j) /\
          read events s =
            APPEND (ENUMERATEL i (rv32_mld_invntt_scale_events a pc)) e` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MULT_CLAUSES; WORD_ADD_0; ENUMERATEL; APPEND; LT; LE_0] THEN
    TRY (ASM_ARITH_TAC THEN NO_TAC) THEN SUBSUMED_ID_MAYCHANGE_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned 4 (word_add a (word(4 * i)):int32)` ASSUME_TAC THENL
     [MATCH_MP_TAC ALIGNED_WORD_ADD THEN
      ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes32 (word_add a (word(4 * i)))) s0 = x i /\
      (!j. i + 1 <= j /\ j < 256 ==>
           read (memory :> bytes32 (word_add a (word(4 * j)))) s0 = x j)`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; GEN_TAC THEN STRIP_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC RV32_MLDSA_INVNTT_EXEC (1--18) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MLDSA_RV32_POLY_LOOP_BRANCH] THEN
    CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN
      REWRITE_TAC[ARITH_RULE `j < i + 1 <=> j < i \/ j = i`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[RV32_MLD_INVNTT_SCALE_PRODUCT; mld_fqscale];
      REWRITE_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC;
                  rv32_mld_invntt_scale_events; APPEND] THEN
      COND_CASES_TAC THEN REWRITE_TAC[]];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
