(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_compress_d10_spec.ml";;
needs "mlkem/riscv/clang21_O2/poly_compress_d10.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_compress_spec.ml";;

let MLKEM_NATIVE_POLY_COMPRESS_D10_CLANG21_O2_EXEC =
  RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
    rv32im_mlkem_multilevel_O2_mlkem_poly_compress_d10_mc (layout_range "mlkem_poly_compress_d10");;

let rv32_compress_d10_events = rv32_compress_iteration 10;;
let rv32_compress_d10_group = rv32_compress_group 10;;
let RV32_COMPRESS_D10_PREFIX =
  RV32_COMPRESS_PREFIX_RULE 10 rv32_compress_d10_group (RV32_COMPRESS_FIELD_RULE 10);;

let RV32_COMPRESS_D10_LOOP = prove
 (rv32_compress_loop_stmt 10 rv32_compress_d10_events rv32_compress_d10_group,
  RV32_COMPRESS_LOOP_TAC 10 rv32_compress_d10_events rv32_compress_d10_group MLKEM_NATIVE_POLY_COMPRESS_D10_CLANG21_O2_EXEC THEN
  RV32_COMPRESS_FINISH_TAC 10 rv32_compress_d10_events rv32_compress_d10_group);;

let MLKEM_NATIVE_POLY_COMPRESS_D10_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_POLY_COMPRESS_D10_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RV32_COMPRESS_FULL_TAC 10 MLKEM_NATIVE_POLY_COMPRESS_D10_CLANG21_O2_EXEC rv32_compress_d10_events
    RV32_COMPRESS_D10_LOOP RV32_COMPRESS_D10_PREFIX);;

let MLKEM_NATIVE_POLY_COMPRESS_D10_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_POLY_COMPRESS_D10_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT, RISCV_CORRECT_OF_FULL_TAC MLKEM_NATIVE_POLY_COMPRESS_D10_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLKEM_NATIVE_POLY_COMPRESS_D10_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_POLY_COMPRESS_D10_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT, RISCV_SAFE_OF_FULL_TAC MLKEM_NATIVE_POLY_COMPRESS_D10_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
