(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_scalar_round_spec.ml";;

let RV32_REJ_SQUEEZE_XOF = prove
 (RV32_REJ_SQUEEZE_XOF_STMT,
  REWRITE_TAC[rv32_rej_xof_state;RV32_KECCAK_SQUEEZE_ADD;ADD_SYM]);;

let RV32_REJ_SCALAR_INITIAL_ROUND = rv32_rej_scalar_round_rule true;;

let RV32_REJ_SCALAR_REFILL_ROUND = rv32_rej_scalar_round_rule false;;
