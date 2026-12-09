(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/invntt_inner_spec.ml";;

let RV32_MLD_INVNTT_INNER = prove
 (RV32_MLD_INVNTT_INNER_STMT,
 REPEAT GEN_TAC THEN STRIP_TAC THEN
 ENSURES_WHILE_UP2_TAC `len:num` `pc+0x705c` `pc+0x70c0` `\j s. read S1 s = word_add a (word(4*(start+j))) /\
     read T4 s = word(4*len) /\ read S2 s = word(start+j) /\ read T6 s = word(start+len) /\
     read S0 s = z /\ read A3 s = word 58728449 /\ read A1 s = word 4294967295 /\
     read A2 s = word 4286586879 /\
     (!i. i < 256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s =
            if start <= i /\ i < start + j \/ start + len <= i /\ i < start + len + j
            then mld_invntt_block z start len m i else m i) /\
     read events s = APPEND (ENUMERATEL j (rv32_mld_invntt_butterfly_events a pc start len)) e` THEN
 REPEAT CONJ_TAC THENL
 [ASM_ARITH_TAC;
  MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ADD_CLAUSES; ARITH_RULE `~(a <= i /\ i < a:num)`; ENUMERATEL; APPEND] THEN
  SUBSUMED_ID_MAYCHANGE_TAC;
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN RV32_NTT_OLD_READS_TAC THEN
  MP_TAC(SPECL [`read events s0`; `word_add a (word(4*(start+j))):int32`; `word(4*len):int32`;
    `start+j:num`; `start+len:num`; `(m:num->int32)(start+j)`; `(m:num->int32)(start+len+j)`;
    `z:int32`; `pc:num`] RV32_MLD_INVNTT_BUTTERFLY) THEN
 REWRITE_TAC[LET_DEF; LET_END_DEF; RV32_MLD_INVNTT_PAIR_ADDRESS; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
 ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN ((RV32_NTT_ALIGNED_TAC THEN NO_TAC) ORELSE (ASM_ARITH_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
   ALL_TAC] THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC RV32_MLDSA_INVNTT_EXEC "s1" THEN ENSURES_FINAL_STATE_TAC THEN
 ASM_REWRITE_TAC[ARITH_RULE `(start+j)+1 < start+len <=> j+1 < len`; GSYM ADD_ASSOC;
                 ENUMERATEL_ADD1; rv32_mld_invntt_butterfly_events; LET_DEF; LET_END_DEF;
                 GSYM APPEND_ASSOC; APPEND] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
 X_GEN_TAC `i:num` THEN DISCH_TAC THEN
 ASM_CASES_TAC `i = start+j` THENL
 [POP_ASSUM SUBST1_TAC THEN ASM_SIMP_TAC[mld_invntt_block; LE_ADD;
   ARITH_RULE `jj < len ==> start + jj < start + len`;
   ARITH_RULE `start + jj < start + jj + 1`; ADD_AC]; ALL_TAC] THEN
 ASM_CASES_TAC `i = start+len+j` THENL
 [POP_ASSUM SUBST1_TAC THEN ASM_SIMP_TAC[mld_invntt_block;
  ARITH_RULE `~(start + len + j < start + len)`;
  ARITH_RULE `start + len <= start + len + j`; ARITH_RULE `start + len + j < start + len + j + 1`;
  ARITH_RULE `j < len ==> start + len + j < start + 2 * len`;
  ARITH_RULE `(start + len + j) - len = start + j`]; ALL_TAC] THEN
 SUBGOAL_THEN `(start <= i /\ i < start+j+1 \/ start+len <= i /\ i < start+len+j+1) <=>
               (start <= i /\ i < start+j \/ start+len <= i /\ i < start+len+j)` SUBST1_TAC THENL
 [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
  MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
 TRY (SUBSUMED_ID_MAYCHANGE_TAC THEN NO_TAC) THEN
 ASM_SIMP_TAC[mld_invntt_block; ARITH_RULE `start+len+len = start+2*len`] THEN
 REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;
