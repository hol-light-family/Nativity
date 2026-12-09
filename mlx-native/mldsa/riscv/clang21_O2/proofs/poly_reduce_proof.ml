(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_reduce_spec.ml";;

let MLDSA_RV32_REDUCE32 = prove
 (MLDSA_RV32_REDUCE32_STMT,
  GEN_TAC THEN REWRITE_TAC[mld_reduce32; GSYM(WORD_NUM_RED_CONV `word_neg(word 8380417):int32`)] THEN
  CONV_TAC WORD_RULE);;

let MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_FULL_STMT,
  mldsa_poly_update_full_tac rv32im_mldsa_multilevel_O2_mldsa_poly_reduce_mc 0x34 0x10 mld_poly_reduce
    `\s. read A2 s = word 4194304 /\ read A3 s = word 4286586879` MLDSA_RV32_REDUCE32);;

let MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RISCV_IMAGE_SUBROUTINE_TAC MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_FULL
    (mldsa_clang21_O2_image_code (layout "mldsa_poly_reduce") 0x34
      rv32im_mldsa_multilevel_O2_mldsa_poly_reduce_mc));;
