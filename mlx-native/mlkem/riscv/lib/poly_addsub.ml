(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/poly_loop.ml";;
needs "lib/riscv/image_exec.ml";;
needs "lib/riscv/image_lift.ml";;
needs "lib/riscv/event_bounds.ml";;
needs "lib/riscv/full.ml";;
needs "lib/layout.ml";;

let rv32_poly_addsub_events = new_definition
 `rv32_poly_addsub_events first branch finish (b:int32) (r:int32) pc i =
    [EventJump(word(pc+branch),word(if i+1<256 then pc+first else pc+finish),(i+1<256));
     EventStore(word_add r (word(2*i)),2); EventLoad(word_add b (word(2*i)),2);
     EventLoad(word_add r (word(2*i)),2)]`;;

let rv32_poly_addsub_terms segment name op16 =
  let entry = layout name in
  vsubst [segment,`segment:byte list`; op16,`op16:int16->int16->int16`;
          mk_small_numeral entry,`routine:num`; mk_small_numeral(entry+4),`first:num`;
          mk_small_numeral(entry+28),`branch:num`; mk_small_numeral(entry+32),`finish:num`];;

let RV32_POLY_ADDSUB_LOOP_RULE ?inline_regs at exec narrow =
 let at,setup,frame,entry_steps = match inline_regs with
  | None -> at,`\r b s. C_ARGUMENTS [r;b] s`,`[PC;A0;A1;A2;A3;A4]`,[1]
  | Some (dst,src,bound,tmp1,tmp2) ->
      let rename=subst [dst,`A0`;src,`A1`;bound,`A2`;tmp1,`A3`;tmp2,`A4`] in
      (at o rename),rename `\r b s. read A0 s=r /\ read A1 s=b /\ read A2 s=word_add b (word 512)`,
      rename `[PC;A0;A1;A3;A4]`,[] in
 let instantiate tm = rand(concl(TOP_DEPTH_CONV BETA_CONV
   (vsubst[setup,`setup:int32->int32->riscvstate->bool`;frame,`regs:((riscvstate,int32)component)list`] (at tm)))) in
 prove
 ((instantiate `!e r b x y pc.
    aligned 2 r /\ aligned 2 b /\ ALL (nonoverlapping (r,512)) [word pc,libmlkem_size; b,512]
    ==> ensures riscv
         (\s. aligned_bytes_loaded s (word(pc+load1)) (segment:byte list) /\
              read PC s = word(pc+routine) /\ setup r b s /\
              (!j. j<256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s = x j) /\
              (!j. j<256 ==> read(memory :> bytes16(word_add b (word(2*j)))) s = y j) /\ read events s = e)
         (\s. read PC s = word(pc+finish) /\
              (!j. j<256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s = (op16:int16->int16->int16) (x j) (y j)) /\
              read events s = APPEND (ENUMERATEL 256 (rv32_poly_addsub_events first branch finish b r pc)) e)
         (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(r,512)])`),
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `256` (at `pc+first`) (at `pc+finish`)
   (at `\i s. read A0 s = word_add r (word(2*i)) /\ read A1 s = word_add b (word(2*i)) /\
          read A2 s = word_add b (word 512) /\
          (!j. j<i ==> read(memory :> bytes16(word_add r (word(2*j)))) s = (op16:int16->int16->int16) (x j) (y j)) /\
          (!j. i<=j /\ j<256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s = x j) /\
          (!j. j<256 ==> read(memory :> bytes16(word_add b (word(2*j)))) s = y j) /\
          read events s = APPEND (ENUMERATEL i (rv32_poly_addsub_events first branch finish b r pc)) e`) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec entry_steps THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; ENUMERATEL; APPEND; LT; LE_0];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
      [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
       CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC])
      [`aligned 2 (word_add r (word(2*i)):int32)`;`aligned 2 (word_add b (word(2*i)):int32)`] THEN
    SUBGOAL_THEN
     `read(memory :> bytes16(word_add r (word(2*i)))) s0 = x i /\
      read(memory :> bytes16(word_add b (word(2*i)))) s0 = y i /\
      (!j. i+1<=j /\ j<256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s0 = x j)`
     STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--7) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[RV32_POLY_ADVANCE_256] THEN
    CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[];ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE;ALL_TAC] THEN CONJ_TAC THENL [CONV_TAC WORD_RULE;ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN REWRITE_TAC[ARITH_RULE `j<i+1 <=> j<i \/ j=i`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[narrow];
      REWRITE_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC;rv32_poly_addsub_events; APPEND] THEN
      COND_CASES_TAC THEN REWRITE_TAC[]];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let RV32_POLY_ADDSUB_FULL_TAC at exec loaded loop trace_args =
  let events = (at `CONS (EventJump(word(pc+finish),ra:int32,T))
                  (ENUMERATEL 256 (rv32_poly_addsub_events first branch finish b r pc))`) in
  EXISTS_TAC (list_mk_abs(trace_args @ [`pc:num`;`ra:int32`],events)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALL;NONOVERLAPPING_CLAUSES;
    MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RISCV_PAGE_ALIGNED_PC) THEN
  SUBGOAL_THEN `aligned 4 (word pc:int32)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC DIVIDES_CONV; ALL_TAC] THEN
  SUBGOAL_THEN (at `aligned_bytes_loaded s0 (word(pc+load1)) (segment:byte list)`) ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
                       loaded) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:(32 address_uarch_event)list`;`r:int32`;`b:int32`;`x:num->int16`;`y:num->int16`;`pc:num`]
               loop) THEN ASM_REWRITE_TAC[C_ARGUMENTS;ALL;NONOVERLAPPING_CLAUSES] THEN
  RISCV_BIGSTEP_TAC exec "s1" THEN RV32_IMAGE_STEPS_TAC exec [2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1(conjuncts b)))) THEN
  REWRITE_TAC[APPEND] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN CONJ_TAC THENL
   [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    MATCH_MP_TAC RV32_ENUMERATEL_INBOUNDS THEN GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[rv32_poly_addsub_events] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC];;
