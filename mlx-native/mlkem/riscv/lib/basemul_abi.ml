(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/event_bounds.ml";;
needs "lib/riscv/full.ml";;
needs "lib/riscv/image_lift.ml";;
needs "lib/riscv/steps.ml";;
needs "lib/layout.ml";;

let rv32_basemul_spills frame n =
  let address j = vsubst [mk_small_numeral(frame-4*j),`off:num`] `word_add stack (word off):int32` in
  let accesses op = mk_list(map (fun j -> vsubst[address j,`p:int32`] op) (rev(1--n)),`:32 address_uarch_event`) in
  accesses `EventStore(p:int32,4)`,accesses `EventLoad(p:int32,4)`;;

let RV32_BASEMUL_IMAGE_FULL_TAC segment loaded (first,branch,frame) k exec loop events =
  let symbol = "mlkem" ^ string_of_int(256*k) ^ "_polyvec_basemul_acc_montgomery_cached" in
  let entry,stop = layout_range symbol in
  let prologue = (first-entry)/4 in
  let saved = (stop-branch)/4-3 in
  let stores,loads = rv32_basemul_spills frame saved in
  let term = fst(strip_comb(lhs(concl(SPEC_ALL events)))) in
  let fn = list_mk_comb(term,[`d:int32`;`a:int32`;`b:int32`;`c:int32`;`pc:num`]) in
  let at = vsubst[mk_small_numeral(stop-4),`ret:num`;stores,`store_events:(32 address_uarch_event)list`;
                  loads,`load_events:(32 address_uarch_event)list`;fn,`f:num->(32 address_uarch_event)list`] in
  let witness = list_mk_abs([`d:int32`;`a:int32`;`b:int32`;`c:int32`;`pc:num`;`stack:int32`;`ra:int32`],
    at `CONS (EventJump(word(pc+ret),ra:int32,T))
         (APPEND load_events (APPEND (ENUMERATEL 128 f) store_events))`) in
  EXISTS_TAC witness THEN MAP_EVERY X_GEN_TAC
   [`e:(32 address_uarch_event)list`;`d:int32`;`a:int32`;`b:int32`;`c:int32`;
    `x:num->int16`;`y:num->int16`;`z:num->int16`;`pc:num`;`mc:num`;`mf:num`;`mr:num`] THEN
  WORD_FORALL_OFFSET_TAC frame THEN MAP_EVERY X_GEN_TAC [`stack:int32`;`ra:int32`] THEN
  REWRITE_TAC[C_ARGUMENTS;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun j ->
    let name = "S" ^ string_of_int j in ENSURES_PRESERVED_TAC (name ^ "_init") (parse_term name)) (0--(saved-1)) THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN (vsubst [segment,`segment:byte list`] `aligned_bytes_loaded s0 (word(pc+load1)) segment`) ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
       loaded) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC exec (1--prologue) THEN
  MP_TAC(SPECL (list_mk_icomb "read" [`events`;mk_var("s" ^ string_of_int prologue,`:riscvstate`)] ::
    [`d:int32`;`a:int32`;`b:int32`;`c:int32`;`x:num->int16`;`y:num->int16`;`z:num->int16`;`pc:num`]) loop) THEN
  ASM_REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;ENUMERATEL;APPEND;MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0;WORD_SUB_0;LT] THEN
  RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(prologue+1)) THEN
  RV32_IMAGE_STEPS_TAC exec ((prologue+2)--(prologue+1+saved+2)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1(conjuncts b)))) THEN
    ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN
    SUBGOAL_THEN (vsubst[fn,`f:num->(32 address_uarch_event)list`;mk_small_numeral(512*k),`n:num`;
                         mk_small_numeral(256*k),`h:num`]
        `memaccess_inbounds (ENUMERATEL 128 (f:num->(32 address_uarch_event)list))
                            [a,n;b,n;c,h] [d,512]`) ASSUME_TAC THENL
     [MATCH_MP_TAC RV32_ENUMERATEL_INBOUNDS THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[events] THEN
      DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      DISCHARGE_MEMACCESS_INBOUNDS_TAC];;
