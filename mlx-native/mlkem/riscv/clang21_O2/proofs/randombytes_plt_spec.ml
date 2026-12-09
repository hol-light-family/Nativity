(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/randombytes_plt.ml";;
needs "lib/riscv/randombytes_plt.ml";;

let MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT =
  rv32_randombytes_plt_correct_stmt `rv32im_mlkem_multilevel_O2_load1`
    `load1:num` `plt_randombytes:num` `got_randombytes:num`;;

let MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT =
  rv32_randombytes_plt_safe_stmt `rv32im_mlkem_multilevel_O2_load1`
    `load1:num` `plt_randombytes:num` `got_randombytes:num`;;

let MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT;;
