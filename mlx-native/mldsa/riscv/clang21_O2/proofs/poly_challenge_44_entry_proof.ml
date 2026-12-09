(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_entry_spec.ml";;

let MLDSA44_CHALLENGE_ENTRY = prove
 (MLDSA44_CHALLENGE_ENTRY_STMT,
  let norm = map (fun i -> WORD_RULE (vsubst[mk_small_numeral (4+4*i),`offset:num`;
       mk_small_numeral(412-4*i),`disp:num`]
       `word_sub (word_add base (word 416)) (word offset):int32 =
         word_add base (word disp)`)) (0--9) in
  GEN_TAC THEN WORD_FORALL_OFFSET_TAC 416 THEN X_GEN_TAC `base:int32` THEN
  REPEAT GEN_TAC THEN REWRITE_TAC(norm @ [C_ARGUMENTS;WORD_RULE
    `word_sub (word_add base (word 416)) (word 416):int32 = base`]) THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (base:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC MLDSA44_CHALLENGE_EXEC (1--15) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC(norm @ [WORD_SUB;WORD_AND_MASK_WORD;APPEND;MAP]) THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC norm);;
