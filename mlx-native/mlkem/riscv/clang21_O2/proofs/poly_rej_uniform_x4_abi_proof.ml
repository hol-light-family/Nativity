(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_abi_spec.ml";;

let RV32_REJ_XOF_ZERO = prove
 (RV32_REJ_XOF_ZERO_STMT,
  REWRITE_TAC[rv32_rej_xof_state;keccak_squeeze]);;

let RV32_REJ_X4_ABI_ALIGNED = rv32_rej_abi_rule 0;;

let RV32_REJ_X4_ABI_REALIGNED = rv32_rej_abi_rule 16;;
