(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_invntt_tomont_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_invntt_layer_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_invntt_scale_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/ntt_zetas_spec.ml";;
needs "mlkem/riscv/lib/invntt_full.ml";;

let MLKEM_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RV32_INVNTT_FULL_TAC (lhs(concl rv32im_mlkem_multilevel_O2_load1)) RV32_MLKEM_INVNTT_EXEC
    RV32_INVNTT_LAYERS RV32_INVNTT_SCALE RV32_MLK_ZETAS_IMAGE MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
    (WORD_RULE `word_add (word(pc+532)) (word 1228):int32 = word(pc+rodata_mlk_zetas)`));;

let MLKEM_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT, RISCV_CORRECT_OF_FULL_TAC MLKEM_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLKEM_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT, RISCV_SAFE_OF_FULL_TAC MLKEM_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
