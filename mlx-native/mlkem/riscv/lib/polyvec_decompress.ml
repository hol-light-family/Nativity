(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/poly_decompress.ml";;
needs "mlkem/riscv/lib/polyvec_serialize.ml";;

let RV32_POLYVEC_DECOMPRESS_COMPOSE_TAC bits k depth steps =
  let packed = bits*32 in
  RV32_POLYVEC_SPLIT_BYTES_TAC k (RV32_DECOMPRESS_PACKED_CHUNK packed) THEN
  steps (fun j ->
    let w = vsubst [mk_small_numeral(256*bits*j),`at:num`;mk_small_numeral(256*bits),`len:num`]
                   `(n DIV 2 EXP at) MOD 2 EXP len` in
    [`read events s`;`read A0 s`;`read A1 s`;w;`pc:num`;`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`] @
    (if depth = 0 then [] else [`read SP s`]) @ [`read RA s`]) THEN
  (if depth=0 then ALL_TAC else
    let normalize = WORD_RULE(vsubst [mk_small_numeral(depth+16),`total:num`;mk_small_numeral depth,`depth:num`]
     `(word_sub (word_add sp (word total)) (word depth):int32 = word_add sp (word 16)) /\
      (word_sub (word_add sp (word depth)) (word depth):int32 = sp)`) in
    RULE_ASSUM_TAC(REWRITE_RULE[normalize]) THEN REWRITE_TAC[normalize] THEN
    CONJ_TAC THENL [ALL_TAC; MONOTONE_MAYCHANGE_TAC]) THEN
  CONJ_TAC THENL
   [POLYVEC_JOIN_TAC k THEN REPEAT CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    (let pow = NUM_EXP_CONV(mk_binop `(EXP):num->num->num` `2` (mk_small_numeral bits)) in
     ASM_SIMP_TAC(REWRITE_RULE[pow] (RV32_DECOMPRESS_FIELD_SLICE bits 256)::ADD_CLAUSES::rv32_polyvec_offsets k));
    MLKEM_VEC2_BYTES_TRACE_TAC];;
