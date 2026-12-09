(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_caddq_spec.ml";;

let MLDSA_RV32_CADDQ = prove
 (MLDSA_RV32_CADDQ_STMT,
  REWRITE_TAC[mld_caddq;GSYM MSB_IVAL;DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN BITBLAST_TAC);;

let MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_SUBROUTINE_FULL_STMT,
  mldsa_poly_update_full_tac rv32im_mldsa_multilevel_O2_mldsa_poly_caddq_mc 0x44 0xc mld_poly_caddq
    `\s. read A2 s = word 8380417` MLDSA_RV32_CADDQ);;

let MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RISCV_IMAGE_SUBROUTINE_TAC MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_SUBROUTINE_FULL
    (mldsa_clang21_O2_image_code (layout "mldsa_poly_caddq") 0x44
      rv32im_mldsa_multilevel_O2_mldsa_poly_caddq_mc));;
