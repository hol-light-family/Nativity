(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/invntt_butterfly.ml";;
needs "mlkem/riscv/lib/ntt_loop.ml";;

let rv32_invntt_butterfly_events = new_definition
 `rv32_invntt_butterfly_events (a:int32) pc start len j =
    let p = word_add a (word(2 * (start + j))) and q = word_add a (word(2 * (start + len + j))) in
    [EventJump (word(pc+mlkem_poly_invntt_tomont_butterfly_branch),word(if j+1<len then pc+mlkem_poly_invntt_tomont_butterfly else pc+mlkem_poly_invntt_tomont_block_next),(j+1<len));
     EventStore (q,2); EventLoad (q,2); EventStore (p,2); EventLoad (p,2); EventLoad (q,2)]`;;


let rv32_invntt_inner_stmt segment =
 (vsubst [segment,`segment:byte list`] `!e a pc start len (m:num->int16) z.
    aligned 2 a /\ nonoverlapping (a,512) (word(pc+load1),load1_size) /\
    0 < len /\ start + 2 * len <= 256
    ==> ensures riscv
        (\s. aligned_bytes_loaded s (word(pc+load1)) (segment:byte list) /\
             read PC s = word(pc+mlkem_poly_invntt_tomont_butterfly) /\ read S4 s = word_add a (word(2 * start)) /\
             read T5 s = word(2 * len) /\ read S5 s = word start /\ read S2 s = word(start+len) /\
             read S1 s = word_sx z /\ read S3 s = word_mul (word_sx z) (word 0xf3010000) /\
             read A1 s = word 4294963967 /\ read T1 s = word 4294963967 /\
             read A6 s = word 33554432 /\ read T0 s = word 20159 /\
             (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = m i) /\ read events s = e)
        (\s. read PC s = word(pc+mlkem_poly_invntt_tomont_block_next) /\
             (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = invntt_block_c z start len m i) /\
             read events s = APPEND (ENUMERATEL len (rv32_invntt_butterfly_events a pc start len)) e)
        (MAYCHANGE [PC; S4; S5; S6; S7; S8; S9] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,512)])`);;

let RV32_INVNTT_INNER_RULE exec butterfly stmt = prove
 (stmt,
 REPEAT GEN_TAC THEN STRIP_TAC THEN
 ENSURES_WHILE_UP2_TAC `len:num` `pc+mlkem_poly_invntt_tomont_butterfly` `pc+mlkem_poly_invntt_tomont_block_next` `\j s. read S4 s = word_add a (word(2*(start+j))) /\
     read T5 s = word(2*len) /\ read S5 s = word(start+j) /\ read S2 s = word(start+len) /\
     read S1 s = word_sx z /\ read S3 s = word_mul (word_sx z) (word 0xf3010000) /\
     read A1 s = word 4294963967 /\ read T1 s = word 4294963967 /\
             read A6 s = word 33554432 /\ read T0 s = word 20159 /\
     (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2*i)))) s =
            if start <= i /\ i < start + j \/ start + len <= i /\ i < start + len + j
            then invntt_block_c z start len m i else m i) /\
     read events s = APPEND (ENUMERATEL j (rv32_invntt_butterfly_events a pc start len)) e` THEN
 REPEAT CONJ_TAC THENL
 [ASM_ARITH_TAC;
  MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ADD_CLAUSES; ARITH_RULE `~(a <= i /\ i < a:num)`; ENUMERATEL; APPEND] THEN
  SUBSUMED_ID_MAYCHANGE_TAC;
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN RV32_NTT_OLD_READS_TAC THEN
  MP_TAC(SPECL [`read events s0`; `word_add a (word(2*(start+j))):int32`; `word(2*len):int32`;
    `start+j:num`; `start+len:num`; `(m:num->int16)(start+j)`; `(m:num->int16)(start+len+j)`;
    `z:int16`; `pc:num`] butterfly) THEN
 REWRITE_TAC[LET_DEF; LET_END_DEF; RV32_NTT_PAIR_ADDRESS; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
 ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN ((RV32_NTT_ALIGNED_TAC THEN NO_TAC) ORELSE (ASM_ARITH_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
   ALL_TAC] THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s1" THEN ENSURES_FINAL_STATE_TAC THEN
 ASM_REWRITE_TAC[ARITH_RULE `(start+j)+1 < start+len <=> j+1 < len`; GSYM ADD_ASSOC;
                 ENUMERATEL_ADD1; rv32_invntt_butterfly_events; LET_DEF; LET_END_DEF;
                 GSYM APPEND_ASSOC; APPEND] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
 X_GEN_TAC `i:num` THEN DISCH_TAC THEN
 ASM_CASES_TAC `i = start+j` THENL
 [POP_ASSUM SUBST1_TAC THEN ASM_SIMP_TAC[invntt_block_c; LE_ADD;
   ARITH_RULE `jj < len ==> start + jj < start + len`;
   ARITH_RULE `start + jj < start + jj + 1`; ADD_AC]; ALL_TAC] THEN
 ASM_CASES_TAC `i = start+len+j` THENL
 [POP_ASSUM SUBST1_TAC THEN ASM_SIMP_TAC[invntt_block_c;
  ARITH_RULE `~(start + len + j < start + len)`;
  ARITH_RULE `start + len <= start + len + j`; ARITH_RULE `start + len + j < start + len + j + 1`;
  ARITH_RULE `j < len ==> start + len + j < start + 2 * len`;
  ARITH_RULE `(start + len + j) - len = start + j`]; ALL_TAC] THEN
 SUBGOAL_THEN `(start <= i /\ i < start+j+1 \/ start+len <= i /\ i < start+len+j+1) <=>
               (start <= i /\ i < start+j \/ start+len <= i /\ i < start+len+j)` SUBST1_TAC THENL
 [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
  MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
 TRY (SUBSUMED_ID_MAYCHANGE_TAC THEN NO_TAC) THEN
 ASM_SIMP_TAC[invntt_block_c; ARITH_RULE `start+len+len = start+2*len`] THEN
 REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;
