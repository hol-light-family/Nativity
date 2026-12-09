(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/lib/ntt_image_spec.ml";;

let MLKEM_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  rv32_ntt_image_correct_stmt `rv32im_mlkem_multilevel_O2_image`;;
let MLKEM_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLKEM_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_ntt_image_full_stmt `rv32im_mlkem_multilevel_O2_image`;;
let MLKEM_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLKEM_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  rv32_ntt_image_safe_stmt `rv32im_mlkem_multilevel_O2_image`;;
let MLKEM_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLKEM_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
