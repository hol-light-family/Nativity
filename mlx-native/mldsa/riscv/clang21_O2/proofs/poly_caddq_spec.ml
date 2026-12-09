(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_reduce_caddq_spec.ml";;

needs "mldsa/riscv/clang21_O2/poly_caddq.ml";;

let MLDSA_RV32_CADDQ_STMT =
 `!v:int32. word_xor
    (word_and (word_or (word_ushr v 31) (word_shl (word_ishr v 31) 1))
              (word_xor (word_add v (word 8380417)) v)) v = mld_caddq v`;;

let MLDSA_RV32_CADDQ = assume_spec MLDSA_RV32_CADDQ_STMT;;

let mldsa_caddq_full_stmt image = mldsa_poly_update_full_stmt image
  rv32im_mldsa_multilevel_O2_mldsa_poly_caddq_mc (layout "mldsa_poly_caddq") 0x44
    `mld_poly_caddq` `[PC;A0;A1;A2;A3;A4;A5;A6]`;;

let MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_SUBROUTINE_FULL_STMT =
 mldsa_caddq_full_stmt false;;

let MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 mldsa_caddq_full_stmt true;;

let MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
