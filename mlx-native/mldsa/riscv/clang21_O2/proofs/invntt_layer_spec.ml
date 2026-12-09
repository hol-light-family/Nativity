(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/invntt_block_spec.ml";;

let mld_invntt_layer_terms stage =
  if stage < 0 || stage >= 8 then failwith "mld_invntt_layer_terms" else
  let count = 1 lsl (7-stage) and width = 1 lsl stage in
  vsubst [mk_small_numeral stage,`stage:num`; mk_small_numeral count,`count:num`;
          mk_small_numeral width,`width:num`];;

let rv32_mld_invntt_layer_events = new_definition
 `rv32_mld_invntt_layer_events a zt pc width count =
      ENUMERATEL count (\b. rv32_mld_invntt_block_events a zt pc (2*width*b) width (2*count-1-b))`;;

let RV32_MLD_INVNTT_LAYER_INV = `\b s. read A7 s = word(2*width*b) /\ read T0 s = word width /\ read T1 s = word(2*count-1-b) /\
             read T2 s = word(2*width) /\ read T3 s = word(8*width) /\ read T4 s = word(4*width) /\
             read T5 s = word_add a (word(4*(2*width*b))) /\ read A5 s = word 256 /\ read A6 s = zt /\
             read A1 s = word 4294967295 /\ read A3 s = word 58728449 /\ read A2 s = word 4286586879 /\
             (!k. k < 256 ==> read(memory :> bytes32(word_add zt (word(4*k)))) s = mld_zeta k) /\
             (!i. i < 256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = mld_invntt_blocks (8-stage) b m i) /\
             read events s = APPEND (ENUMERATEL b (\b. rv32_mld_invntt_block_events a zt pc (2*width*b) width (2*count-1-b))) e`;;

let rv32_mld_invntt_layer_stmt stage =
  let at = mld_invntt_layer_terms stage in
  let body = at `aligned 4 a /\ aligned 4 zt /\
    nonoverlapping (a,1024) (word(pc + load1),load1_size) /\ nonoverlapping (a,1024) (zt,1024)
    ==> ensures riscv
        (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
             read PC s = word(pc+0x7040) /\ read A7 s = word 0 /\ read T0 s = word width /\
             read T1 s = word(2*count-1) /\ read T2 s = word(2*width) /\ read T3 s = word(8*width) /\ read T4 s = word(4*width) /\
             read T5 s = a /\ read A5 s = word 256 /\ read A6 s = zt /\
             read A1 s = word 4294967295 /\ read A3 s = word 58728449 /\ read A2 s = word 4286586879 /\
             (!k. k < 256 ==> read(memory :> bytes32(word_add zt (word(4*k)))) s = mld_zeta k) /\
             (!i. i < 256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = m i) /\ read events s = e)
        (\s. read PC s = word(pc+0x70d0) /\
             (!i. i < 256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = mld_invntt_blocks (8-stage) count m i) /\
             read events s = APPEND (rv32_mld_invntt_layer_events a zt pc width count) e)
        (MAYCHANGE [PC; A7; T1; T5; T6; S0; S1; S2; S3; S4; S5; S6; S7; S8; S9] ,,
         MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,1024)])` in
  list_mk_forall ([`e:(32 address_uarch_event)list`; `a:int32`; `zt:int32`; `pc:num`; `m:num->int32`],body);;

let RV32_MLD_INVNTT_LAYER_RULE stage =
 let at = mld_invntt_layer_terms stage in
 prove (rv32_mld_invntt_layer_stmt stage,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
 ENSURES_WHILE_UP2_TAC (at `count:num`) `pc+0x7040` `pc+0x70d0` (at RV32_MLD_INVNTT_LAYER_INV) THEN
 REPEAT CONJ_TAC THENL
 [CONV_TAC NUM_REDUCE_CONV;
  MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[mld_invntt_blocks; SUB_0; ADD_CLAUSES; MULT_CLAUSES; WORD_ADD_0; ENUMERATEL; APPEND] THEN
  SUBSUMED_ID_MAYCHANGE_TAC;
  X_GEN_TAC `b:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0";
  MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rv32_mld_invntt_layer_events] THEN SUBSUMED_ID_MAYCHANGE_TAC] THEN
  MP_TAC(SPECL [`read events s0`; `a:int32`; `zt:int32`; `pc:num`; at `2*width*b:num`; at `width:num`;
   at `2*count-1-b:num`; at `mld_invntt_blocks (8-stage) b (m:num->int32)`; at `mld_zeta(2*count-1-b):int32`] RV32_MLD_INVNTT_BLOCK) THEN
 ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
 SUBGOAL_THEN (at `read(memory :> bytes32(word_add zt (word(4*(2*count-1-b))))) s0 = mld_zeta(2*count-1-b)`) ASSUME_TAC THENL
 [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
 ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC RV32_MLDSA_INVNTT_EXEC "s1" THEN
  ENSURES_FINAL_STATE_TAC THEN
 ASM_SIMP_TAC[ARITH_RULE (at `2*width*b + 2*width < 256 <=> b+1<count`);
   ARITH_RULE (at `2*width*b + 2*width = 2*width*(b+1)`);
   ARITH_RULE `(n-1-b)-1 = n-1-(b+1)`; ADD_ASSOC; ENUMERATEL_ADD1; GSYM APPEND_ASSOC] THEN
  REWRITE_TAC[REWRITE_RULE[ADD1](CONJUNCT2 mld_invntt_blocks)] THEN CONV_TAC NUM_REDUCE_CONV);;

let RV32_MLD_INVNTT_LAYERS  = assuming_proofs (fun () ->
  map RV32_MLD_INVNTT_LAYER_RULE (0--7));;
