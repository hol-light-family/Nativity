(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_round_spec.ml";;

let RV32_REJ_SAMPLE_COUNT = prove
 (RV32_REJ_SAMPLE_COUNT_STMT,
  REWRITE_TAC[rv32_rej_samples;LENGTH_SUB_LIST] THEN ARITH_TAC);;

let RV32_REJ_X4_INITIAL_ROUND = rv32_rej_round_rule true;;

let RV32_REJ_X4_REFILL_ROUND = rv32_rej_round_rule false;;
