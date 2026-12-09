(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_loop_spec.ml";;

let MLDSA_RV32_POLY_LOOP_BRANCH = prove
 (MLDSA_RV32_POLY_LOOP_BRANCH_STMT,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_RULE
   `word_add (word_add a (word (4 * i))) (word 4):int32 =
    word_add a (word (4 * i + 4))`] THEN
  REWRITE_TAC[RISCV_WORD_ADD_LCANCEL_EQ; GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i < 256 ==> 4 * i + 4 < 2 EXP 32`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;
