(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/invntt_inner.ml";;

let rv32_invntt_block_events = new_definition
 `rv32_invntt_block_events (a:int32) (zt:int32) pc start len k =
   CONS (EventJump (word(pc+mlkem_poly_invntt_tomont_block_branch),word(if start+2*len<256 then pc+mlkem_poly_invntt_tomont_block else pc+mlkem_poly_invntt_tomont_layer_next),
                    (start+2*len<256)))
     (APPEND (ENUMERATEL len (rv32_invntt_butterfly_events a pc start len))
             [EventLoad (word_add zt (word(2*k)),2)])`;;

let rv32_invntt_block_stmt segment =
 (vsubst [segment,`segment:byte list`] `!e a zt pc start len k (m:num->int16) z.
    aligned 2 a /\ aligned 2 zt /\ nonoverlapping (a,512) (word(pc+load1),load1_size) /\
    0 < len /\ start + 2 * len <= 256 /\ 0 < k /\ k < 128
    ==> ensures riscv
        (\s. aligned_bytes_loaded s (word(pc+load1)) (segment:byte list) /\
             read PC s = word(pc+mlkem_poly_invntt_tomont_block) /\ read T2 s = word start /\ read T3 s = word len /\
             read T4 s = word k /\ read T5 s = word(2*len) /\ read T6 s = word(4*len) /\
             read S0 s = word_add a (word(2*start)) /\ read A3 s = word 256 /\ read A7 s = zt /\
             read A5 s = word 0xf3010000 /\ read A1 s = word 4294963967 /\ read T1 s = word 4294963967 /\
             read A6 s = word 33554432 /\ read T0 s = word 20159 /\
             read(memory :> bytes16(word_add zt (word(2*k)))) s = z /\
             (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = m i) /\ read events s = e)
        (\s. read PC s = word(if start+2*len<256 then pc+mlkem_poly_invntt_tomont_block else pc+mlkem_poly_invntt_tomont_layer_next) /\
             read T2 s = word(start+2*len) /\ read T4 s = word(k-1) /\
             read S0 s = word_add a (word(2*(start+2*len))) /\
             (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = invntt_block_c z start len m i) /\
             read events s = APPEND (rv32_invntt_block_events a zt pc start len k) e)
        (MAYCHANGE [PC; T2; T4; S0; S1; S2; S3; S4; S5; S6; S7; S8; S9] ,,
         MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,512)])`);;

let RV32_INVNTT_BLOCK_RULE exec inner stmt = prove
 (stmt,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
 SUBGOAL_THEN `aligned 2 (word_add zt (word(2*k)):int32)` ASSUME_TAC THENL [RV32_NTT_ALIGNED_TAC; ALL_TAC] THEN
 RV32_IMAGE_STEPS_TAC exec [1] THEN
 RULE_ASSUM_TAC(REWRITE_RULE[WORD_SHL_WORD; ARITH_RULE `2 EXP 1 = 2`; ARITH_RULE `k*2 = 2*k`]) THEN
 RV32_IMAGE_STEPS_TAC exec (2--7) THEN
  MP_TAC(SPECL [`read events s7`; `a:int32`; `pc:num`; `start:num`; `len:num`; `m:num->int16`; `z:int16`] inner) THEN
 ASM_REWRITE_TAC[GSYM WORD_ADD] THEN RISCV_BIGSTEP_TAC exec "s8" THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC exec (9--12) THEN
 ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[rv32_invntt_block_events; APPEND; GSYM APPEND_ASSOC; GSYM WORD_ADD;
   VAL_WORD; DIMINDEX_32; WORD_REDUCE_CONV `val(word 256:int32)`] THEN
 ASM_SIMP_TAC[MOD_LT; ARITH_RULE `start+2*len <= 256 ==> start+2*len < 2 EXP 32`; ARITH_RULE `256 < 2 EXP 32`] THEN
 SUBGOAL_THEN `word(k+4294967295):int32 = word(k-1)` SUBST1_TAC THENL
 [SUBGOAL_THEN `k = (k-1)+1` (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
   [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD; BITBLAST_RULE
     `word_add (word_add v (word 1)) (word 4294967295):int32 = v`]]; ALL_TAC] THEN
 COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;
