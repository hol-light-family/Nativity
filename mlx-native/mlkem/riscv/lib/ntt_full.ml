(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/ntt_layer.ml";;
needs "mlkem/lib/mlkem_native_ntt_correct.ml";;
needs "lib/riscv/event_bounds.ml";;
needs "lib/riscv/full.ml";;

let RV32_NTT_BLOCK_BOUNDS = prove
 (`!a zt pc start len k.
      start + 2*len <= 256 /\ k < 128 ==>
      memaccess_inbounds (rv32_ntt_block_events a zt pc start len k) [a,512; zt,256] [a,512]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rv32_ntt_block_events] THEN
  GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN
  REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THENL
   [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    MATCH_MP_TAC RV32_ENUMERATEL_INBOUNDS THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[rv32_ntt_butterfly_events; LET_DEF; LET_END_DEF] THEN
    DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;

let RV32_NTT_LAYER_BOUNDS = map (fun stage ->
  let at = ntt_layer_terms stage in
  prove (at `!a zt pc. memaccess_inbounds (rv32_ntt_layer_events a zt pc width count)
                          [a,512; zt,256] [a,512]`,
    REPEAT GEN_TAC THEN REWRITE_TAC[rv32_ntt_layer_events] THEN
    MATCH_MP_TAC RV32_ENUMERATEL_INBOUNDS THEN X_GEN_TAC `b:num` THEN BETA_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RV32_NTT_BLOCK_BOUNDS THEN ASM_ARITH_TAC)) (0--6);;

let rv32_ntt_trace =
  let pass stage =
    let at = ntt_layer_terms stage in
    let jump = if stage=6 then `EventJump(word(pc+mlkem_poly_ntt_layer_branch),word(pc+mlkem_poly_ntt_restore):int32,F)`
               else `EventJump(word(pc+mlkem_poly_ntt_layer_branch),word(pc+mlkem_poly_ntt_layer_setup):int32,T)` in
    list_mk_icomb "CONS" [jump; at `rv32_ntt_layer_events a (word(pc+rodata_mlk_zetas)) pc width count`] in
  let exit = `[EventJump(word(pc+mlkem_poly_ntt_return),ra:int32,T);
               EventLoad(sp:int32,4); EventLoad(word_add sp (word 4),4);
               EventLoad(word_add sp (word 8),4); EventLoad(word_add sp (word 12),4);
               EventLoad(word_add sp (word 16),4); EventLoad(word_add sp (word 20),4);
               EventLoad(word_add sp (word 24),4); EventLoad(word_add sp (word 28),4)]` in
  let enter = `[EventStore(sp:int32,4); EventStore(word_add sp (word 4),4);
                EventStore(word_add sp (word 8),4); EventStore(word_add sp (word 12),4);
                EventStore(word_add sp (word 16),4); EventStore(word_add sp (word 20),4);
                EventStore(word_add sp (word 24),4); EventStore(word_add sp (word 28),4)]` in
  let parts = mk_list(exit::rev(map pass (0--6))@[enter],type_of exit) in
  list_mk_abs([`a:int32`;`pc:num`;`sp:int32`;`ra:int32`],
    vsubst [parts,`parts:((32 address_uarch_event)list)list`]
           `ITLIST APPEND parts []:(32 address_uarch_event)list`);;

let RV32_NTT_PASS_TAC exec layers stage =
  let at = ntt_layer_terms stage and n = 18 + 10 * stage in
  let state = mk_var("s" ^ string_of_int(n+7),`:riscvstate`) in
  let current = vsubst [state,`s:riscvstate`] `read events s` in
  let transform = REWRITE_RULE[NUM_REDUCE_CONV (at `2 EXP stage`)]
     (SPEC (mk_small_numeral stage) (GEN `l:num` (CONJUNCT2 ntt_layers_c))) in
  let next = REWRITE_RULE[CONJUNCT1 ntt_layers_c] (CONV_RULE (ONCE_DEPTH_CONV NUM_SUC_CONV) transform) in
  RV32_IMAGE_STEPS_TAC exec ((n+1)--(n+7)) THEN
  MP_TAC(SPECL [current; `a:int32`; `word(pc+rodata_mlk_zetas):int32`; `pc:num`;
                at `ntt_layers_c stage (x:num->int16)`] (el stage layers)) THEN
  ANTS_TAC THENL
  [ASM_REWRITE_TAC[WORD_ADD] THEN REPEAT CONJ_TAC THEN
   ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
  ASM_REWRITE_TAC[CONJUNCT1 ntt_layers_c] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(n+8)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM next]) THEN
  RV32_IMAGE_STEPS_TAC exec ((n+9)--(n+10));;

let RV32_NTT_FULL_TAC segment exec layers zetas loaded table_address =
  EXISTS_TAC rv32_ntt_trace THEN
 MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`; `a:int32`; `x:num->int16`; `pc:num`;
   `addr_memcpy:num`; `addr_memset:num`; `addr_randombytes:num`] THEN WORD_FORALL_OFFSET_TAC 32 THEN
 MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`] THEN
 REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; PAIRWISE; ALL; NONOVERLAPPING_CLAUSES] THEN
 DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
 MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC ("initial_" ^ name_of r) r)
           [`S0`; `S1`; `S2`; `S3`; `S4`; `S5`; `S6`; `S7`] THEN ENSURES_INIT_TAC "s0" THEN
 FIRST_ASSUM(ASSUME_TAC o MATCH_MP zetas) THEN
 SUBGOAL_THEN (vsubst[segment,`segment:byte list`] `aligned_bytes_loaded s0 (word(pc+load1)) (segment:byte list)`) ASSUME_TAC THENL
 [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`]
                   loaded) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
  MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]; ALL_TAC] THEN
 RV32_IMAGE_STEPS_TAC exec (1--18) THEN
 RULE_ASSUM_TAC(REWRITE_RULE[table_address]) THEN
  MAP_EVERY (RV32_NTT_PASS_TAC exec layers) (0--6) THEN
  RV32_IMAGE_STEPS_TAC exec (89--98) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[LET_DEF; LET_END_DEF; NTT_LAYERS_C_CORRECT];
    W(fun (_,w) -> let _,body = dest_exists w in EXISTS_TAC (rhs(el 1(conjuncts body)))) THEN
 REWRITE_TAC[ITLIST; APPEND; APPEND_NIL; GSYM APPEND_ASSOC] THEN
 MAP_EVERY (fun th -> ASSUME_TAC(SPECL [`a:int32`;`word(pc+rodata_mlk_zetas):int32`;`pc:num`] th))
           RV32_NTT_LAYER_BOUNDS THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC];;
