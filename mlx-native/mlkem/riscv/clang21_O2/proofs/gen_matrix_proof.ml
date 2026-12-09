(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_abi_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_rule.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_k3_sites_spec.ml";;

let MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  prove(MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
   MATCH_ACCEPT_TAC(rv32_gen_matrix_full_rule MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT RV32_GEN_MATRIX_ABI_K3));;
let MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  prove(MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
   MATCH_ACCEPT_TAC(rv32_gen_matrix_full_rule MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT RV32_GEN_MATRIX_ABI_K4));;
