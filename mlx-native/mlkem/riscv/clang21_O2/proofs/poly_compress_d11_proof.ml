(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_compress_d11_spec.ml";;
needs "mlkem/riscv/clang21_O2/poly_compress_d11.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_compress_spec.ml";;

let MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_EXEC =
  RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
    rv32im_mlkem_multilevel_O2_mlkem_poly_compress_d11_mc (layout_range "mlkem_poly_compress_d11");;

let rv32_compress_d11_events = rv32_compress_iteration 11;;
let rv32_compress_d11_group = rv32_compress_group 11;;
let RV32_COMPRESS_D11_PREFIX =
  RV32_COMPRESS_PREFIX_RULE 11 rv32_compress_d11_group (RV32_COMPRESS_FIELD_RULE 11);;

let RV32_COMPRESS_D11_LOOP = prove
 (rv32_compress_loop_stmt 11 rv32_compress_d11_events rv32_compress_d11_group,
  RV32_COMPRESS_LOOP_TAC 11 rv32_compress_d11_events rv32_compress_d11_group MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_EXEC THEN
  RV32_COMPRESS_FINISH_TAC 11 rv32_compress_d11_events rv32_compress_d11_group);;

let MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RV32_COMPRESS_FULL_TAC 11 MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_EXEC rv32_compress_d11_events
    RV32_COMPRESS_D11_LOOP RV32_COMPRESS_D11_PREFIX);;

let MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT, RISCV_CORRECT_OF_FULL_TAC MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT, RISCV_SAFE_OF_FULL_TAC MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
