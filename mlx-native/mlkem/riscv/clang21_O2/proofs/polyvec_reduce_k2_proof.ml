(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/polyvec_reduce_k2_spec.ml";;
needs "lib/riscv/calls.ml";;
needs "lib/riscv/full.ml";;
needs "lib/mlkem_native_image.ml";;

let PVREDUCE_CALLEE_CODE,_ = MLKEM_NATIVE_CLANG21_O2_IMAGE_CODE_RULES
  "mlkem_poly_reduce" rv32im_mlkem_multilevel_O2_mlkem_poly_reduce_mc;;

let PVREDUCE_CALL_TAC xs n =
  USE_THEN "reduce" (fun th -> RV32_IMAGE_CALL_TAC
    MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_EXEC PVREDUCE_CALLEE_CODE th
    [`read events s`; `read A0 s`; xs; `pc + mlkem_poly_reduce`; `read RA s`] n);;

let PVREDUCE_SECOND_POLY = WORD_RULE
    `word_add a (word(512 + 2 * i)):int32 =
     word_add (word_add a (word 512)) (word(2 * i))`;;

(* The call returns to 0xa5b4. After restoring RA and S0, the wrapper
   tail-calls the same leaf for the second 256 coefficients. *)

let MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  X_CHOOSE_THEN `f:int32->num->int32->(32 address_uarch_event)list`
    (LABEL_TAC "reduce") MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_FULL THEN
  EXISTS_TAC `\(a:int32) pc (sp:int32) (ra:int32).
    APPEND (f (word_add a (word 512)) (pc + mlkem_poly_reduce) ra)
     (APPEND [EventJump (word(pc + 0xa5c8),word(pc + mlkem_poly_reduce),T);
              EventLoad (word_add sp (word 8),4);
              EventLoad (word_add sp (word 12),4)]
      (APPEND (f a (pc + mlkem_poly_reduce) (word(pc + 0xa5b4)))
              [EventJump (word(pc + 0xa5b0),word(pc + mlkem_poly_reduce),T);
               EventStore (word_add sp (word 8),4);
               EventStore (word_add sp (word 12),4)]))` THEN
  MAP_EVERY X_GEN_TAC
   [`e:(32 address_uarch_event)list`; `a:int32`; `x:num->int16`; `pc:num`;
    `addr_memcpy:num`; `addr_memset:num`; `addr_randombytes:num`] THEN
  WORD_FORALL_OFFSET_TAC 16 THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`] THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI;
              ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_PRESERVED_TAC "s0_init" `S0` THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
   `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mlkem_multilevel_O2_load1`
   ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL
     [`s0:riscvstate`; `pc:num`; `addr_memcpy:num`; `addr_memset:num`;
      `addr_randombytes:num`] MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN
    REWRITE_TAC[ALIGNED_WORD] THEN
    MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)];
    ALL_TAC] THEN
  POLYVEC_SPLIT_TAC 2 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PVREDUCE_SECOND_POLY]) THEN
  RV32_IMAGE_STEPS_TAC MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_EXEC (1--5) THEN
  RV32_JALR_STEP_TAC MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_EXEC
    `word(pc + mlkem_poly_reduce):int32` 6 THEN
  PVREDUCE_CALL_TAC `x:num->int16` 7 THEN
  RV32_IMAGE_STEPS_TAC MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_EXEC (8--12) THEN
  RV32_JALR_STEP_TAC MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_EXEC
    `word(pc + mlkem_poly_reduce):int32` 13 THEN
  PVREDUCE_CALL_TAC `\i. (x:num->int16)(256 + i)` 14 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [POLYVEC_JOIN_TAC 2 THEN ASM_SIMP_TAC[PVREDUCE_SECOND_POLY];
    W(fun (_,w) -> let _,body = dest_exists w in
      EXISTS_TAC (rhs(el 1 (conjuncts body)))) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  RISCV_CORRECT_OF_FULL_TAC
    MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  RISCV_SAFE_OF_FULL_TAC
    MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
