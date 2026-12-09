(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_k3_sites_spec.ml";;

let RV32_GEN_MATRIX_ABI_K3_SITES = map(fun d->map(rv32_gen_matrix_k3_sites_rule d) [false;true]) [0;16];;

let MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_AT_SEED_COPIES = prove
 (MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_AT_SEED_COPIES_STMT,
   MATCH_ACCEPT_TAC(rv32_gen_matrix_full_rule MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_AT_SEED_COPIES_STMT RV32_GEN_MATRIX_ABI_K3_SITES));;
