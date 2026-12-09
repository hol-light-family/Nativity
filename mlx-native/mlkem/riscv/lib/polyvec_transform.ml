(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/polyvec_calls.ml";;
needs "lib/riscv/image_exec.ml";;

let RV32_POLYVEC_TRANSFORM_COMPOSE_TAC segment loaded reads saved depth k full trace steps =
  let total = depth + 16 in
  X_CHOOSE_THEN `f:int32->num->int32->int32->(32 address_uarch_event)list`
    (LABEL_TAC "callee") full THEN EXISTS_TAC trace THEN
  MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`; `a:int32`; `x:num->int16`;
    `pc:num`; `addr_memcpy:num`; `addr_memset:num`; `addr_randombytes:num`] THEN
  WORD_FORALL_OFFSET_TAC total THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`] THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; PAIRWISE; ALL;
              NONOVERLAPPING_CLAUSES] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun (name,reg) -> ENSURES_PRESERVED_TAC name reg) saved THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN (vsubst [segment,`segment:byte list`]
     `aligned_bytes_loaded s0 (word(pc+load1)) (segment:byte list)`)
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`; `pc:num`; `addr_memcpy:num`;
                         `addr_memset:num`; `addr_randombytes:num`]
                        loaded) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN
    REWRITE_TAC[ALIGNED_WORD] THEN
    MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC reads THEN
  POLYVEC_SPLIT_TAC k THEN RULE_ASSUM_TAC(REWRITE_RULE(rv32_polyvec_offsets k)) THEN
  steps (fun j ->
    let data = if j = 0 then `x:num->int16` else
      vsubst [mk_small_numeral(256*j),`n:num`] `\i. (x:num->int16)(n+i)` in
    [`read events s`; `read A0 s`; data; `pc:num`; `addr_memcpy:num`;
     `addr_memset:num`; `addr_randombytes:num`; `read SP s`; `read RA s`]);;

let RV32_POLYVEC_TRANSFORM_FINISH_TAC depth k =
  let normalize = WORD_RULE(vsubst
    [mk_small_numeral(depth+16),`total:num`; mk_small_numeral depth,`scratch:num`]
    `(word_sub (word_add sp (word total)) (word scratch):int32 = word_add sp (word 16)) /\
     (word_sub (word_add sp (word scratch)) (word scratch):int32 = sp)`) in
  RULE_ASSUM_TAC(REWRITE_RULE[normalize; o_DEF]) THEN REWRITE_TAC[normalize] THEN
  CONJ_TAC THENL [CONJ_TAC THENL
    [REWRITE_TAC[IMP_CONJ] THEN POLYVEC_CASES_TAC THEN ASM_SIMP_TAC(rv32_polyvec_offsets k);
     MLKEM_VEC2_BYTES_TRACE_TAC]; MONOTONE_MAYCHANGE_TAC];;

let RV32_POLYVEC_TRANSFORM_UNROLLED_TAC segment loaded reads depth full exec wrapper callee sites =
  let trace = rv32_polyvec_trace ~frame:depth full wrapper callee sites [`a:int32`,512] [8;12] in
  RV32_POLYVEC_TRANSFORM_COMPOSE_TAC segment loaded reads ["initial_s0",`S0`] depth
    (length sites) full trace (RV32_POLYVEC_IMAGE_STEPS_TAC reads exec (layout callee) sites);;
