(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_ntt_block_spec.ml";;

let RV32_NTT_BLOCK = RV32_NTT_BLOCK_RULE RV32_MLKEM_NTT_EXEC RV32_NTT_INNER RV32_NTT_BLOCK_STMT;;
