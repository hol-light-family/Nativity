(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_correct_spec.ml";;

let RV32_GEN_MATRIX_ABI_K3_CORRECT = map(fun d->map(rv32_gen_matrix_abi_correct_rule 3 d) [false;true]) [0;16];;

let RV32_GEN_MATRIX_ABI_K4_CORRECT = map(fun d->map(rv32_gen_matrix_abi_correct_rule 4 d) [false;true]) [0;16];;

let MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
   MATCH_ACCEPT_TAC(rv32_gen_matrix_correct_rule MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT RV32_GEN_MATRIX_ABI_K3_CORRECT));;

let MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
   MATCH_ACCEPT_TAC(rv32_gen_matrix_correct_rule MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT RV32_GEN_MATRIX_ABI_K4_CORRECT));;
