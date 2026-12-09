(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/polyvec_bytes.ml";;
needs "lib/riscv/full.ml";;
needs "lib/mlkem_native_image.ml";;

needs "lib/riscv/polyvec_calls.ml";;

let rv32_polyvec_trace ?frame full wrapper callee sites buffers spills =
  rv32_polyvec_call_trace ?frame full (layout wrapper) (layout callee) sites buffers spills;;

let RV32_POLYVEC_CALLS_TAC exec code callee sites args =
  let entry = vsubst [mk_small_numeral(layout callee),`offset:num`] `pc + offset` in
  let target = mk_comb(`word:num->int32`,entry) in
  let rec steps j start = function
    | [] -> ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
    | site::more ->
      (* The extra state after each JALR is the callee's big step. *)
      let jump = site / 4 + 1 + j in
      RV32_IMAGE_STEPS_TAC exec (start--(jump-1)) THEN
      RV32_JALR_STEP_TAC exec target jump THEN
      USE_THEN "callee" (fun th -> RV32_IMAGE_CALL_TAC exec code th
        ([`read events s`] @ args j @ [entry;`read RA s`]) (jump+1)) THEN
      steps (j+1) (jump+2) more in
  steps 0 1 sites;;

let rv32_polyvec_offsets k =
  map (fun j -> SPEC (mk_small_numeral(512 * j))
    (WORD_RULE `!n. word_add a (word(n + 2 * i)):int32 =
                    word_add (word_add a (word n)) (word(2 * i))`)) (1--(k-1));;

let RV32_POLYVEC_REDUCE_COMPOSE_TAC segment loaded saved full trace steps k =
  X_CHOOSE_THEN `f:int32->num->int32->(32 address_uarch_event)list`
    (LABEL_TAC "callee") full THEN EXISTS_TAC trace THEN
  MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`; `a:int32`;
    `x:num->int16`; `pc:num`; `addr_memcpy:num`; `addr_memset:num`; `addr_randombytes:num`] THEN
  WORD_FORALL_OFFSET_TAC 16 THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`] THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; ALLPAIRS; ALL;
              NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun (name,reg) -> ENSURES_PRESERVED_TAC name reg) saved THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
    (vsubst [segment,`segment:byte list`]
      `aligned_bytes_loaded s0 (word(pc+load1)) segment`)
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`; `pc:num`; `addr_memcpy:num`;
                         `addr_memset:num`; `addr_randombytes:num`]
                        loaded) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN
    REWRITE_TAC[ALIGNED_WORD] THEN
    MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]; ALL_TAC] THEN
  POLYVEC_SPLIT_TAC k THEN RULE_ASSUM_TAC(REWRITE_RULE(rv32_polyvec_offsets k)) THEN
  steps (fun j ->
    [`read A0 s`; if j = 0 then `x:num->int16` else
      vsubst [mk_small_numeral(256*j),`n:num`] `\i. (x:num->int16)(n+i)`]) THEN
  CONJ_TAC THENL
   [POLYVEC_JOIN_TAC k THEN ASM_SIMP_TAC(rv32_polyvec_offsets k);
    MLKEM_VEC2_BYTES_TRACE_TAC];;

let RV32_POLYVEC_REDUCE_UNROLLED_TAC segment loaded full exec code wrapper sites =
  let callee = "mlkem_poly_reduce" in
  let trace = rv32_polyvec_trace full wrapper callee sites [`a:int32`,512] [8;12] in
  RV32_POLYVEC_REDUCE_COMPOSE_TAC segment loaded ["s0_init",`S0`] full trace
    (RV32_POLYVEC_CALLS_TAC exec code callee sites) (length sites);;
