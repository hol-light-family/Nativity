(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_loop_65_87_spec.ml";;

let MLDSA_SIGN_CHALLENGE_ADVANCE_BLOCK = prove
 (MLDSA_SIGN_CHALLENGE_ADVANCE_BLOCK_STMT,
  REWRITE_TAC[mldsa_rv32_challenge_state;GSYM ADD1;keccak_squeeze]);;

let MLDSA_SIGN_CHALLENGE_BLOCK_BYTE = prove
 (MLDSA_SIGN_CHALLENGE_BLOCK_BYTE_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `mld_shake256_byte seedlen challenge (136*block+cursor) =
     (word_subword (mldsa_rv32_challenge_state seedlen challenge block) (8*cursor,8):byte)`
   SUBST1_TAC THENL
   [REWRITE_TAC[mld_shake256_byte;mld_keccak_squeeze_byte;mldsa_rv32_challenge_state;
                LET_DEF;LET_END_DEF;ARITH_RULE `136+136*b+t = (b+1)*136+t`] THEN
    ASM_SIMP_TAC[DIV_MULT_ADD;MOD_MULT_ADD;DIV_LT;MOD_LT;ADD_CLAUSES;ARITH];
    ALL_TAC] THEN
  MP_TAC(SPECL [`mldsa_rv32_challenge_state seedlen challenge block`;`136`] NUM_OF_BYTELIST_STATE_BYTES) THEN
  REWRITE_TAC[ARITH_RULE `136<=200`;ARITH_RULE `8*136=1088`] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  ASM_SIMP_TAC[MLD_CHALLENGE_BYTELIST_DIGIT;VAL_WORD;DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL] THEN
  SIMP_TAC[MOD_LT;REWRITE_RULE[DIMINDEX_8;ARITH] (ISPEC `byte:byte` VAL_BOUND)]);;
