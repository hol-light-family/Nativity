(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/steps.ml";;

let RV32_POLY_ADVANCE_256 = prove
 (`!i (a:int32). i < 256 ==>
      (~(word_add (word_add a (word(2 * i))) (word 2) =
         word_add a (word 512)) <=> i + 1 < 256)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_RULE
   `word_add (word_add a (word(2 * i))) (word 2):int32 =
    word_add a (word(2 * i + 2))`; RISCV_WORD_ADD_LCANCEL_EQ] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i < 256 ==> 2 * i + 2 < 2 EXP 32`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let RV32_STRIDE_BRANCH_RULE count stride bias =
  let args = [stride;bias;stride*count+bias] in
  let inst = vsubst(map2 (fun n v -> mk_small_numeral n,v) args [`d:num`;`b:num`;`last:num`]) in
  let at = vsubst [mk_small_numeral count,`groups:num`] in
  prove (inst(at `!i (p:int32). i < groups ==>
            (~(word_add (word_add p (word(d*i+b))) (word d) = word_add p (word last)) <=>
             i+1 < groups)`),
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; RISCV_WORD_ADD_LCANCEL_EQ] THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE(inst(at `i < groups ==> (d*i+b)+d < 4294967296`))] THEN ASM_ARITH_TAC);;

let RV32_ENUMERATEL_8 = map (fun j ->
  REWRITE_RULE[NUM_SUC_CONV(mk_comb(`SUC`,mk_small_numeral j))]
    (INST [mk_small_numeral j,`n:num`] (CONJUNCT2 ENUMERATEL))) (0--7);;

let RV32_WORD_NEXT_LT_32 = prove
 (`!i. i<32 ==> (~(word_add (word i) (word 1):int32 = word 32) <=> i+1<32)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD;GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<32 ==> i+1<2 EXP 32`;ARITH] THEN ASM_ARITH_TAC);;
