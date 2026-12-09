(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_reduce_caddq_spec.ml";;

needs "mldsa/riscv/clang21_O2/poly_reduce.ml";;

let MLDSA_RV32_REDUCE32_STMT =
 `!v:int32. word_add (word_mul (word_ishr (word_add v (word 4194304)) 23) (word 4286586879)) v =
             mld_reduce32 v`;;

let MLDSA_RV32_REDUCE32 = assume_spec MLDSA_RV32_REDUCE32_STMT;;

let mldsa_reduce_full_stmt image = mldsa_poly_update_full_stmt image
  rv32im_mldsa_multilevel_O2_mldsa_poly_reduce_mc (layout "mldsa_poly_reduce") 0x34
    `mld_poly_reduce` `[PC;A0;A1;A2;A3;A4;A5]`;;

let MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_FULL_STMT =
 mldsa_reduce_full_stmt false;;

let MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 mldsa_reduce_full_stmt true;;

let MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
