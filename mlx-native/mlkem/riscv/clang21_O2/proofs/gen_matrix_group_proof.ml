(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_group_spec.ml";;

let RV32_GEN_MATRIX_GROUPS_K3 = map (fun g->map (RV32_GEN_MATRIX_GROUP_RULE 3 g) [false;true]) (0--1);;

let RV32_GEN_MATRIX_GROUPS_K4 = map (fun g->map (RV32_GEN_MATRIX_GROUP_RULE 4 g) [false;true]) (0--3);;
