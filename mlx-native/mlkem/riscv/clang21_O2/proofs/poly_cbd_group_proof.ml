(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_cbd_group_spec.ml";;

let RV32_CBD_GROUP_RULE = rv32_cbd_unrolled_group MLKEM_RANDOM_WRAPPER_EXEC `rv32im_mlkem_multilevel_O2_load1`;;
