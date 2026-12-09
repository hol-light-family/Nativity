(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_cbd_group_spec.ml";;

let RV32_CBD_LOOP_RULE = assuming_proofs (fun () -> rv32_cbd_unrolled_loop MLKEM_RANDOM_WRAPPER_EXEC `rv32im_mlkem_multilevel_O2_load1`);;

let MLKEM_POLY_CBD3_CLANG21_O2_FULL =
  RV32_CBD_LOOP_RULE 3 4 3 MLKEM_POLY_CBD3_CLANG21_O2_GROUP 0xb778 0xb810;;
let MLKEM_POLY_CBD2_CLANG21_O2_FULL =
  RV32_CBD_LOOP_RULE 2 8 4 MLKEM_POLY_CBD2_CLANG21_O2_GROUP 0xb664 0xb75c;;
