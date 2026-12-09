(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/image_lift.ml";;
needs "lib/riscv/image_memory.ml";;
needs "lib/riscv/calls.ml";;

let SHA3_STACK_OFFSETS =
  [WORD_RULE `word_sub (word_add sp (word 320)) (word 320):int32 = sp`;
   WORD_RULE `word_sub (word_add sp (word 320)) (word 288):int32 = word_add sp (word 32)`];;

let SHA3_INIT_WITH_TAC segment loaded image_reads =
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; PAIRWISE;
              ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_PRESERVED_TAC "s0_init" `S0` THEN ENSURES_PRESERVED_TAC "s1_init" `S1` THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN (vsubst [segment,`segment:byte list`]
      `aligned_bytes_loaded s0 (word(pc+load1)) segment`)
    ASSUME_TAC THENL
    [MATCH_MP_TAC (SPECL [`s0:riscvstate`; `pc:num`; `addr_memcpy:num`; `val(mf:int32)`;
                          `addr_randombytes:num`] loaded) THEN
     ASM_REWRITE_TAC[] THEN UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN
     REWRITE_TAC[ALIGNED_WORD] THEN MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)];
     RISCV_TRACK_IMAGE_TAC image_reads];;
let SHA3_EXTERNAL_THEN th ttac =
  FIRST_ASSUM(fun lib -> ttac (MATCH_MP (SPECL [`mf:int32`; `ea:int32`; `el:num`; `ev:num`] th) lib));;

let SHA3_GOT_AT_TAC image_reads got state =
  RISCV_RESTORE_IMAGE_TAC image_reads state THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC (REWRITE_RULE[WORD_VAL] (MATCH_MP got th)));;
let SHA3_CLEAR_AT_TAC got state next exec th args =
  got state THEN
  MP_TAC (SPECL (map (vsubst [state,`s:riscvstate`]) args) th) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    ASM_REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    CONV_TAC (LAND_CONV WORD_REDUCE_CONV) THEN RISCV_BIGSTEP_TAC exec next THENL
     [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC]];;

let SHA3_WITH_TRACE name th =
  let v,_ = dest_exists(concl th) in X_CHOOSE_THEN (mk_var(name,type_of v)) (LABEL_TAC name) th;;
