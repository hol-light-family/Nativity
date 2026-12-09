(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/lib/polyvec_transform.ml";;
needs "lib/riscv/image_lift.ml";;
needs "common/mlkem_mldsa.ml";;

let RV32_POLYVEC_POINTWISE_COMPOSE_TAC segment loaded reads k binary regs full trace steps =
  let buffers = if binary then [`r:int32`;`b:int32`] else [`r:int32`] in
  let values = if binary then [`x:num->int16`;`y:num->int16`] else [`x:num->int16`] in
  X_CHOOSE_THEN (mk_var("f",type_of(fst(dest_exists(concl full))))) (LABEL_TAC "callee") full THEN
  EXISTS_TAC trace THEN MAP_EVERY X_GEN_TAC
    ([`e:(32 address_uarch_event)list`] @ buffers @ values @ [`pc:num`;`mc:num`;`mf:num`;`mr:num`]) THEN
  WORD_FORALL_OFFSET_TAC 16 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; PAIRWISE; ALLPAIRS; ALL;
              NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC (name_of r ^ "_init") r) regs THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN (vsubst [segment,`segment:byte list`]
    `aligned_bytes_loaded s0 (word(pc+load1)) (segment:byte list)`) ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
                      loaded) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC reads THEN
  MAP_EVERY (fun _ -> POLYVEC_SPLIT_TAC k) values THEN
  RULE_ASSUM_TAC(REWRITE_RULE(rv32_polyvec_offsets k)) THEN
  steps (fun j ->
    let slice v = if j=0 then v else vsubst[v,`x:num->int16`;mk_small_numeral(256*j),`n:num`]
      `\i. (x:num->int16)(n+i)` in
    [`read events s`;`read A0 s`] @ (if binary then [`read A1 s`] else []) @ map slice values @
      [`pc:num`;`mc:num`;`mf:num`;`mr:num`;`read RA s`]) THEN
  CONJ_TAC THENL
   [POLYVEC_JOIN_TAC k THEN RULE_ASSUM_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF;tomont_3329;o_THM]) THEN
    ASM_SIMP_TAC([LET_DEF;LET_END_DEF;tomont_3329;o_THM] @ rv32_polyvec_offsets k);
    MLKEM_VEC2_BYTES_TRACE_TAC];;

let RV32_POLYVEC_POINTWISE_UNROLLED_TAC segment loaded reads opname k exec full sites =
  let binary = opname = "add" in
  let regs = if binary then [`S0`;`S1`] else [`S0`] in
  let wrapper = "mlkem" ^ string_of_int(256*k) ^ "_polyvec_" ^ opname
  and callee = "mlkem_poly_" ^ opname in
  let buffers = if binary then [`r:int32`,512;`b:int32`,512] else [`r:int32`,512] in
  let trace = rv32_polyvec_trace ~frame:0 full wrapper callee sites buffers
    (if binary then [4;8;12] else [8;12]) in
  RV32_POLYVEC_POINTWISE_COMPOSE_TAC segment loaded reads k binary regs full trace
    (RV32_POLYVEC_IMAGE_STEPS_TAC reads exec (layout callee) sites);;
