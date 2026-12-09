(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/layout.ml";;
needs "lib/riscv/calls.ml";;
needs "riscv/proofs/consttime.ml";;

(* Both two-polynomial serialization wrappers spill ra, s0 and s1, call
   the scalar routine on the first polynomial, restore the spill frame,
   then tail-call the same routine on the second polynomial. *)

let MLKEM_VEC2_BYTES_TRACE wrapper callee stride_in stride_out =
  let lo = layout wrapper in
  vsubst (map (fun (n,v) -> mk_small_numeral n,v)
    [layout callee,`callee_offset:num`; lo+28,`call_offset:num`;
     lo+32,`return_offset:num`; lo+60,`tail_offset:num`;
     stride_in,`stride_in:num`; stride_out,`stride_out:num`])
    `\(a:int32) (r:int32) pc (sp:int32) (ra:int32).
    APPEND (f (word_add a (word stride_in)) (word_add r (word stride_out)) (pc + callee_offset) ra)
     (APPEND [EventJump (word(pc+tail_offset),word(pc+callee_offset),T);
              EventLoad (word_add sp (word 4),4); EventLoad (word_add sp (word 8),4);
              EventLoad (word_add sp (word 12),4)]
      (APPEND (f a r (pc+callee_offset) (word(pc+return_offset)))
              [EventJump (word(pc+call_offset),word(pc+callee_offset),T);
               EventStore (word_add sp (word 4),4); EventStore (word_add sp (word 8),4);
               EventStore (word_add sp (word 12),4)]))`;;

let MLKEM_VEC_BYTES_INIT_TAC segment loaded ?(frame=16) ?(saved=["s0_init",`S0`;"s1_init",`S1`]) fullth trace data =
  X_CHOOSE_THEN (mk_var("f",type_of(fst(dest_exists(concl fullth)))))
    (LABEL_TAC "callee") fullth THEN
  EXISTS_TAC trace THEN
  MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`; `r:int32`; `a:int32`; data; `pc:num`;
    `addr_memcpy:num`; `addr_memset:num`; `addr_randombytes:num`] THEN
  WORD_FORALL_OFFSET_TAC frame THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`] THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI;
              PAIRWISE; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun (name,reg) -> ENSURES_PRESERVED_TAC name reg) saved THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN (vsubst [segment,`segment:byte list`]
      `aligned_bytes_loaded s0 (word(pc+load1)) segment`)
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`; `pc:num`; `addr_memcpy:num`;
                         `addr_memset:num`; `addr_randombytes:num`]
                        loaded) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
    MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]; ALL_TAC];;

let MLKEM_VEC2_BYTES_STEPS_TAC exec code entry data0 data1 =
  let target = mk_comb(`word:num->int32`,entry) in
  let call data next = USE_THEN "callee" (fun th ->
    RV32_IMAGE_CALL_TAC exec code th
      [`read events s`; `read A0 s`; `read A1 s`; data; entry; `read RA s`] next) in
  RV32_IMAGE_STEPS_TAC exec (1--7) THEN
  RV32_JALR_STEP_TAC exec target 8 THEN call data0 9 THEN
  RV32_IMAGE_STEPS_TAC exec (10--16) THEN
  RV32_JALR_STEP_TAC exec target 17 THEN call data1 18 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let MLKEM_VEC2_BYTES_TRACE_TAC =
  W(fun (_,w) -> let _,body = dest_exists w in
                 EXISTS_TAC (rhs (el 1 (conjuncts body)))) THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;;
