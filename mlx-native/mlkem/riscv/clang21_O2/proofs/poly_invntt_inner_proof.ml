(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_invntt_inner_spec.ml";;

let RV32_INVNTT_INNER = RV32_INVNTT_INNER_RULE RV32_MLKEM_INVNTT_EXEC RV32_INVNTT_BUTTERFLY RV32_INVNTT_INNER_STMT;;
