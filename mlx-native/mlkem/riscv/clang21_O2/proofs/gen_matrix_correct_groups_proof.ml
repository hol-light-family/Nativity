(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_correct_groups_spec.ml";;

let RV32_GEN_MATRIX_COPIES_K3_CORRECT = rv32_gen_matrix_copies_correct_rule 3 RV32_GEN_MATRIX_COPIES_K3_FULL;;

let RV32_GEN_MATRIX_COPIES_K4_CORRECT = rv32_gen_matrix_copies_correct_rule 4 RV32_GEN_MATRIX_COPIES_K4_FULL;;

let RV32_GEN_MATRIX_GROUPS_K3_CORRECT = map (fun g->map (rv32_gen_matrix_group_correct_rule 3 g) [false;true]) (0--1);;

let RV32_GEN_MATRIX_GROUPS_K4_CORRECT = map (fun g->map (rv32_gen_matrix_group_correct_rule 4 g) [false;true]) (0--3);;
