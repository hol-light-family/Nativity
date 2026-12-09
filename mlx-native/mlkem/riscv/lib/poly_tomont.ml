(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/poly_tomont_row.ml";;
needs "lib/riscv/image_lift.ml";;
needs "lib/riscv/full.ml";;
needs "lib/layout.ml";;

install_layout (layout_labels ["mlkem_poly_tomont",
  ["loop",0x14; "branch",0x38; "return",0x3c]]);;

let rv32_tomont_loop_events = new_definition
 `rv32_tomont_loop_events (a:int32) pc i =
    [EventJump(word(pc+mlkem_poly_tomont_branch),word(if i + 1 < 256 then pc+mlkem_poly_tomont_loop else pc+mlkem_poly_tomont_return),
               (i + 1 < 256));
     EventStore(word_add a (word(2 * i)),2);
     EventLoad(word_add a (word(2 * i)),2)]`;;

let RV32_TOMONT_LOOP_INBOUNDS = prove
 (`!n a pc. n <= 256 ==>
      memaccess_inbounds (ENUMERATEL n (rv32_tomont_loop_events a pc))
                         [a,512] [a,512]`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ENUMERATEL; memaccess_inbounds_def; ALL];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ENUMERATEL; MEMACCESS_INBOUNDS_APPEND] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[rv32_tomont_loop_events] THEN
      DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

let rv32_tomont_loop_stmt segment =
 (vsubst [segment,`segment:byte list`] `!e a x pc. aligned 2 a /\ nonoverlapping (a,512) (word(pc+load1),load1_size)
    ==> ensures riscv
         (\s. aligned_bytes_loaded s (word(pc+load1)) (segment:byte list) /\
              read PC s = word(pc+mlkem_poly_tomont_loop) /\ read A0 s = a /\
              read A1 s = word_add a (word 512) /\ read A4 s = word 4294963967 /\
              read A2 s = word 1353 /\ read A3 s = word 0x50490000 /\
              (!j. j < 256 ==> read (memory :> bytes16(word_add a (word(2*j)))) s = x j) /\
              read events s = e)
         (\s. read PC s = word(pc+mlkem_poly_tomont_return) /\
              (!j. j < 256 ==> read (memory :> bytes16(word_add a (word(2*j)))) s = montred_scalar (word_mul (word_sx (x j)) (word 1353))) /\
              read events s = APPEND (ENUMERATEL 256 (rv32_tomont_loop_events a pc)) e)
         (MAYCHANGE [PC; A0; A5; A6] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,512)])`);;

let RV32_TOMONT_LOOP_RULE exec stmt = prove
 (stmt,
  RV32_TOMONT_ROW_TAC exec `pc+mlkem_poly_tomont_loop` `pc+mlkem_poly_tomont_return`
    `A0` `A1` `A4` `rv32_tomont_loop_events` rv32_tomont_loop_events);;

let RV32_TOMONT_FULL_TAC segment exec loaded loop =
  EXISTS_TAC `\r pc ra. CONS (EventJump(word(pc+mlkem_poly_tomont_return),ra:int32,T))
                             (ENUMERATEL 256 (rv32_tomont_loop_events r pc))` THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI;
                                 NONOVERLAPPING_CLAUSES; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN (vsubst [segment,`segment:byte list`] `aligned_bytes_loaded s0 (word(pc+load1)) (segment:byte list)`) ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
                      loaded) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC exec (1--5) THEN
  MP_TAC(SPECL[`read events s5`;`r:int32`;`x:num->int16`;`pc:num`] loop) THEN
  ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  RISCV_BIGSTEP_TAC exec "s6" THEN RV32_IMAGE_STEPS_TAC exec [7] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[tomont_3329; o_THM; RV32_TOMONT_LANE] THEN
  W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1(conjuncts b)))) THEN
  REWRITE_TAC[APPEND] THEN ONCE_REWRITE_TAC[MEMACCESS_INBOUNDS_CONS] THEN CONJ_TAC THENL
   [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    MATCH_MP_TAC RV32_TOMONT_LOOP_INBOUNDS THEN ARITH_TAC];;
