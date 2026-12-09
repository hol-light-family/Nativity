(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/polyvec_calls.ml";;

let RV32_POLYVEC_MULCACHE_COMPOSE_TAC k steps =
  POLYVEC_SPLIT_TAC k THEN RULE_ASSUM_TAC(REWRITE_RULE(rv32_polyvec_offsets k)) THEN
  steps (fun j ->
    let data = if j=0 then `x:num->int16` else
      vsubst[mk_small_numeral(256*j),`n:num`] `\i. (x:num->int16)(n+i)` in
    [`read events s`;`read A0 s`;`read A1 s`;data;`pc:num`;`addr_memcpy:num`;
     `addr_memset:num`;`addr_randombytes:num`;`read RA s`]) THEN
  CONJ_TAC THENL
    [POLYVEC_CASES_TAC THEN
     RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN
     ASM_SIMP_TAC(map (fun j -> SPEC (mk_small_numeral(256*j))
       (WORD_RULE `!n. word_add r (word(n+2*i)):int32 = word_add (word_add r (word n)) (word(2*i))`))
       (1--(k-1)));
     MLKEM_VEC2_BYTES_TRACE_TAC];;
