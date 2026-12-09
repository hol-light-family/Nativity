(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/basemul_pair_spec.ml";;

let RV32_BASEMUL_K2_PAIR = RV32_BASEMUL_PAIR_RULE 2 RV32_BASEMUL_K2_EXEC;;

let RV32_BASEMUL_K3_PAIR = RV32_BASEMUL_PAIR_RULE 3 RV32_BASEMUL_K3_EXEC;;

let RV32_BASEMUL_K4_PAIR = RV32_BASEMUL_PAIR_RULE 4 RV32_BASEMUL_K4_EXEC;;
