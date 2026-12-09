(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "mlkem/riscv/lib/cbd_unrolled.ml";;

let RV32_CBD_GROUP_RULE = assuming_proofs (fun () -> rv32_cbd_unrolled_group MLKEM_RANDOM_WRAPPER_EXEC `rv32im_mlkem_multilevel_O2_load1`);;

let MLKEM_POLY_CBD3_CLANG21_O2_GROUP =
  RV32_CBD_GROUP_RULE 3 4 3 0x249249 0xb778 0xb810;;

let MLKEM_POLY_CBD2_CLANG21_O2_GROUP =
  RV32_CBD_GROUP_RULE 2 8 4 0x55555555 0xb664 0xb75c;;
