(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_use_hint_32_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let MLDSA_USE_HINT32_ITER = prove
 (MLDSA_USE_HINT32_ITER_STMT,
  let exec = RISCV_MK_EXEC_RULE rv32_mldsa_use_hint32_mc in
  let hi = REWRITE_RULE[LET_DEF;LET_END_DEF;
    BITBLAST_RULE `word_ushr (word_shl v 6) 28:int32 =
                   word_and (word_ushr v 22) (word 15)`]
    MLDSA_SIGNING_DECOMPOSE32_HI
  and lo = REWRITE_RULE[LET_DEF;LET_END_DEF] MLDSA_SIGNING_DECOMPOSE32_LO in
  let normalize = REWRITE_RULE[MLDSA_SIGNING_CMASK;hi;lo;word_ile;IVAL_WORD_0] in
  let branch = W(fun (asl,_) ->
    let decisions = filter (fun th ->
      forall (fun v -> type_of v <> `:riscvstate`) (frees(concl th)))
      (map snd asl) in
    MLDSA_SIGNING_BRANCH_TAC THEN MAP_EVERY ASSUME_TAC decisions) in
  let finish n =
    RV32_IMAGE_STEPS_TAC exec (n--(n+3)) THEN ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[mldsa_use_hint32_events;mld_use_hint_32;LET_DEF;LET_END_DEF] THEN
    ASM_CASES_TAC `word_add h (word 4) = limit:int32` THEN ASM_REWRITE_TAC[APPEND] THEN
    ONCE_REWRITE_TAC[BITBLAST_RULE
       `word_and (word_add v (word 1)) (word 15):int32 =
         word_and (word_add (word_and v (word 15)) (word 1)) (word 15)`;
     BITBLAST_RULE
       `word_and (word_add v (word 4294967295)) (word 15):int32 =
         word_and (word_add (word_and v (word 15)) (word 4294967295)) (word 15)`] THEN
    REWRITE_TAC[hi; mld_decompose_hi_32; LET_DEF; LET_END_DEF;
     BITBLAST_RULE `word_and (word_and v (word 15)) (word 15):int32 = word_and v (word 15)`;
     BITBLAST_RULE `word_add v (word 4294967295):int32 = word_sub v (word 1)`] in
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  RV32_IMAGE_STEPS_TAC exec (1--20) THEN RULE_ASSUM_TAC normalize THEN
  ASM_CASES_TAC `y:int32 = word 0` THENL
   [branch THEN finish 21;
    branch THEN RV32_IMAGE_STEPS_TAC exec (21--25) THEN
    RULE_ASSUM_TAC normalize THEN
    ASM_CASES_TAC `&0 < ival(mld_decompose_lo_32 x)` THENL
     [branch THEN RV32_IMAGE_STEPS_TAC exec (26--28) THEN finish 29;
      branch THEN RV32_IMAGE_STEPS_TAC exec (26--27) THEN finish 28]]);;
