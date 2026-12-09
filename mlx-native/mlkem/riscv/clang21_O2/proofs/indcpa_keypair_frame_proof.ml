(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_frame_spec.ml";;

let RV32_NONZERO_BELOW_SP = prove
 (RV32_NONZERO_BELOW_SP_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING] THEN STRIP_TAC THEN
  DISCH_TAC THEN FIRST_ASSUM (MP_TAC o check(is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`0`;`depth-k:num`] THEN ASM_REWRITE_TAC[LT_0; WORD_ADD_0] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_add (word_sub sp (word depth)) (word (depth-k)):int32 =
                word_sub sp (word k)` SUBST1_TAC THENL
    [ASM_SIMP_TAC[WORD_SUB; WORD_RULE
      `word_add (word_sub x y) (word_sub y z):int32 = word_sub x z`]; ASM_REWRITE_TAC[]] THEN ASM_ARITH_TAC);;

let MLKEM512_INDCPA_KEYPAIR_NOISE_NONNULL =
  RV32_KEYPAIR_NOISE_NONNULL_RULE 5856 [3104];;

let MLKEM1024_INDCPA_KEYPAIR_NOISE_NONNULL =
  RV32_KEYPAIR_NOISE_NONNULL_RULE 15584 [2592;6688];;
