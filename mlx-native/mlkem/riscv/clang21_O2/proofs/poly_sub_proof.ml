(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_sub_spec.ml";;
needs "mlkem/riscv/clang21_O2/poly_sub.ml";;
needs "mlkem/riscv/lib/poly_addsub.ml";;

let RV32_SUB_EXEC = RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
  rv32im_mlkem_multilevel_O2_mlkem_poly_sub_mc (layout_range "mlkem_poly_sub");;

let rv32_poly_sub_terms = rv32_poly_addsub_terms `rv32im_mlkem_multilevel_O2_load1`
  "mlkem_poly_sub" `word_sub:int16->int16->int16`;;

let RV32_POLY_SUB_LOOP = RV32_POLY_ADDSUB_LOOP_RULE rv32_poly_sub_terms RV32_SUB_EXEC
  (BITBLAST_RULE `!(u:int16) v. word_zx (word_sub (word_sx u) (word_sx v):int32):int16 = word_sub u v`);;

let MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RV32_POLY_ADDSUB_FULL_TAC rv32_poly_sub_terms RV32_SUB_EXEC MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
    RV32_POLY_SUB_LOOP [`b:int32`;`r:int32`]);;

let MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  RISCV_CORRECT_OF_FULL_TAC MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  RISCV_SAFE_OF_FULL_TAC MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
