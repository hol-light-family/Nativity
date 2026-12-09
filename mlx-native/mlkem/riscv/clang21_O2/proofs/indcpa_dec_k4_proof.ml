(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_dec_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_dec.ml";;

let MLKEM_NATIVE_INDCPA_DEC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_INDCPA_DEC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT, RV32_INDCPA_DEC_TAC true 4);;

let MLKEM_NATIVE_INDCPA_DEC_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_INDCPA_DEC_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT, RV32_INDCPA_DEC_TAC false 4);;
