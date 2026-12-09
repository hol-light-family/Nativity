(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_copies_spec.ml";;

let RV32_GEN_MATRIX_COPIES_K3_FULL = RV32_GEN_MATRIX_COPIES_RULE 3 true;;

let RV32_GEN_MATRIX_COPIES_K4_FULL = RV32_GEN_MATRIX_COPIES_RULE 4 true;;

let RV32_GEN_MATRIX_COPIES_K3_SAFE = RV32_GEN_MATRIX_COPIES_RULE 3 false;;

let RV32_GEN_MATRIX_COPIES_K4_SAFE = RV32_GEN_MATRIX_COPIES_RULE 4 false;;
