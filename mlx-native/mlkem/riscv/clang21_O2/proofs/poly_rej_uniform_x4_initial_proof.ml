(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_initial_spec.ml";;

let RV32_REJ_LEN_WORD = prove
 (RV32_REJ_LEN_WORD_STMT,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC(DEPTH_CONV NUM_EXP_CONV) THEN
  MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[LENGTH_SUB_LIST;SUB_0] THEN ARITH_TAC);;

let RV32_REJ_X4_INITIAL = RV32_REJ_X4_INITIAL_PROOF ();;
