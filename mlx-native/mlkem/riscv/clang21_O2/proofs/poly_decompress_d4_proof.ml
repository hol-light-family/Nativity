(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_decompress_d4_spec.ml";;
needs "mlkem/riscv/clang21_O2/poly_decompress_d4.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_decompress_spec.ml";;

let MLKEM_NATIVE_POLY_DECOMPRESS_D4_CLANG21_O2_EXEC =
  RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
    rv32im_mlkem_multilevel_O2_mlkem_poly_decompress_d4_mc (layout_range "mlkem_poly_decompress_d4");;

let rv32_decompress_d4_events = rv32_decompress_iteration 4;;

let RV32_DECOMPRESS_D4_LOOP = prove
 (rv32_decompress_loop_stmt 4 rv32_decompress_d4_events,
  RV32_DECOMPRESS_LOOP_TAC 4 rv32_decompress_d4_events MLKEM_NATIVE_POLY_DECOMPRESS_D4_CLANG21_O2_EXEC THEN
  RV32_DECOMPRESS_FINISH_TAC 4 rv32_decompress_d4_events);;

let MLKEM_NATIVE_POLY_DECOMPRESS_D4_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_POLY_DECOMPRESS_D4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RV32_DECOMPRESS_FULL_TAC 4 MLKEM_NATIVE_POLY_DECOMPRESS_D4_CLANG21_O2_EXEC
    rv32_decompress_d4_events RV32_DECOMPRESS_D4_LOOP);;

let MLKEM_NATIVE_POLY_DECOMPRESS_D4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_POLY_DECOMPRESS_D4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  RISCV_CORRECT_OF_FULL_TAC MLKEM_NATIVE_POLY_DECOMPRESS_D4_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLKEM_NATIVE_POLY_DECOMPRESS_D4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_POLY_DECOMPRESS_D4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  RISCV_SAFE_OF_FULL_TAC MLKEM_NATIVE_POLY_DECOMPRESS_D4_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
