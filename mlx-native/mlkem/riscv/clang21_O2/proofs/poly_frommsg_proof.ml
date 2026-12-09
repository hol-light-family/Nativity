(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_frommsg_spec.ml";;
needs "mlkem/riscv/clang21_O2/poly_frommsg.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_decompress_spec.ml";;

let MLKEM_NATIVE_POLY_FROMMSG_CLANG21_O2_EXEC =
  RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
    rv32im_mlkem_multilevel_O2_mlkem_poly_frommsg_mc (layout_range "mlkem_poly_frommsg");;

let rv32_frommsg_events = rv32_decompress_iteration 1;;

let RV32_FROMMSG_LOOP = prove
 (rv32_decompress_loop_stmt 1 rv32_frommsg_events,
  RV32_DECOMPRESS_LOOP_TAC 1 rv32_frommsg_events MLKEM_NATIVE_POLY_FROMMSG_CLANG21_O2_EXEC THEN
  RV32_DECOMPRESS_FINISH_TAC 1 rv32_frommsg_events);;

let MLKEM_NATIVE_POLY_FROMMSG_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_POLY_FROMMSG_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RV32_DECOMPRESS_FULL_TAC 1 MLKEM_NATIVE_POLY_FROMMSG_CLANG21_O2_EXEC
    rv32_frommsg_events RV32_FROMMSG_LOOP);;

let MLKEM_NATIVE_POLY_FROMMSG_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_POLY_FROMMSG_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  RISCV_CORRECT_OF_FULL_TAC MLKEM_NATIVE_POLY_FROMMSG_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLKEM_NATIVE_POLY_FROMMSG_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_POLY_FROMMSG_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  RISCV_SAFE_OF_FULL_TAC MLKEM_NATIVE_POLY_FROMMSG_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
