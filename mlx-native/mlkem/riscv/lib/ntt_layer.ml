(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/ntt_block.ml";;

let ntt_layer_terms stage =
  if stage < 0 || stage >= 7 then failwith "ntt_layer_terms" else
  let count = 1 lsl stage and width = 1 lsl (7-stage) in
  vsubst [mk_small_numeral stage,`stage:num`; mk_small_numeral count,`count:num`;
          mk_small_numeral width,`width:num`];;

let rv32_ntt_layer_events = new_definition
 `rv32_ntt_layer_events a zt pc width count =
      ENUMERATEL count (\b. rv32_ntt_block_events a zt pc (2*width*b) width (count+b))`;;

let RV32_NTT_LAYER_INV = `\b s. read T0 s = word(2*width*b) /\ read T1 s = word width /\ read T2 s = word(count+b) /\
             read T3 s = word(2*width) /\ read T4 s = word(4*width) /\
             read T5 s = word_add a (word(2*(2*width*b))) /\ read A2 s = word 256 /\ read A5 s = zt /\
             read A3 s = word 0xf3010000 /\ read A6 s = word 4294963967 /\
             (!k. k < 128 ==> read(memory :> bytes16(word_add zt (word(2*k)))) s = iword(EL k mlk_zetas)) /\
             (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = ntt_blocks_c stage b m i) /\
             read events s = APPEND (ENUMERATEL b (\b. rv32_ntt_block_events a zt pc (2*width*b) width (count+b))) e`;;

let rv32_ntt_layer_stmt segment stage =
  let at = ntt_layer_terms stage in
  let body = at (vsubst[segment,`segment:byte list`] `aligned 2 a /\ aligned 2 zt /\
    nonoverlapping (a,512) (word(pc+load1),load1_size) /\ nonoverlapping (a,512) (zt,256)
    ==> ensures riscv
        (\s. aligned_bytes_loaded s (word(pc+load1)) (segment:byte list) /\
             read PC s = word(pc+mlkem_poly_ntt_block) /\ read T0 s = word 0 /\ read T1 s = word width /\
             read T2 s = word count /\ read T3 s = word(2*width) /\ read T4 s = word(4*width) /\
             read T5 s = a /\ read A2 s = word 256 /\ read A5 s = zt /\
             read A3 s = word 0xf3010000 /\ read A6 s = word 4294963967 /\
             (!k. k < 128 ==> read(memory :> bytes16(word_add zt (word(2*k)))) s = iword(EL k mlk_zetas)) /\
             (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = m i) /\ read events s = e)
        (\s. read PC s = word(pc+mlkem_poly_ntt_layer_next) /\
             (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = ntt_blocks_c stage count m i) /\
             read events s = APPEND (rv32_ntt_layer_events a zt pc width count) e)
        (MAYCHANGE [PC; T0; T2; T5; T6; S0; S1; S2; S3; S4; S5; S6; S7] ,,
         MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,512)])`) in
  list_mk_forall ([`e:(32 address_uarch_event)list`; `a:int32`; `zt:int32`; `pc:num`; `m:num->int16`],body);;

let RV32_NTT_LAYER_RULE segment exec block stage =
 let at = ntt_layer_terms stage in
 prove (rv32_ntt_layer_stmt segment stage,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
 ENSURES_WHILE_UP2_TAC (at `count:num`) `pc+mlkem_poly_ntt_block` `pc+mlkem_poly_ntt_layer_next` (at RV32_NTT_LAYER_INV) THEN
 REPEAT CONJ_TAC THENL
 [CONV_TAC NUM_REDUCE_CONV;
  MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ntt_blocks_c; ADD_CLAUSES; MULT_CLAUSES; WORD_ADD_0; ENUMERATEL; APPEND] THEN
  SUBSUMED_ID_MAYCHANGE_TAC;
  X_GEN_TAC `b:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0";
  MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rv32_ntt_layer_events] THEN SUBSUMED_ID_MAYCHANGE_TAC] THEN
  MP_TAC(SPECL [`read events s0`; `a:int32`; `zt:int32`; `pc:num`; at `2*width*b:num`; at `width:num`;
   at `count+b:num`; at `ntt_blocks_c stage b (m:num->int16)`; at `iword(EL (count+b) mlk_zetas):int16`] block) THEN
 ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
 SUBGOAL_THEN (at `read(memory :> bytes16(word_add zt (word(2*(count+b))))) s0 = iword(EL (count+b) mlk_zetas)`) ASSUME_TAC THENL
 [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
 ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
  ENSURES_FINAL_STATE_TAC THEN
 ASM_SIMP_TAC[ARITH_RULE (at `2*width*b + 2*width < 256 <=> b+1<count`);
   ARITH_RULE (at `2*width*b + 2*width = 2*width*(b+1)`);
   ADD_ASSOC; ENUMERATEL_ADD1; GSYM APPEND_ASSOC] THEN
  REWRITE_TAC[REWRITE_RULE[ADD1](CONJUNCT2 ntt_blocks_c)] THEN CONV_TAC NUM_REDUCE_CONV);;
